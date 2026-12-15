# Record per-toplevel-statement lowering IR for whole .jl files.
#
# Usage:
#   julia --project=. moonbit/tools/record_whole_lowering.jl <out.tsv> <files.txt>
#
# Each input file is parsed once; every meaningful toplevel statement becomes
# one TSV record (same base64 schema as official_ir_cases.tsv):
#   file#stmtN  index  flags  filter  b64(desc)  b64("")  b64(source)  b64(expected)
#   start_line  path
#
# `path` is plain UTF-8 (not base64); its presence also tells the batch
# runner that all records share one Julia module for unique-name counters.
#
# This uses the non-incremental JuliaLowering.lower(mod, statement) API, so it
# covers expression/definition lowering in sequence but not runtime module
# creation or macro invocation (files with macros may fail on both sides).
using Base64

include(raw"C:\Juliacode\parser\julia-master-1\JuliaLowering\src\JuliaLowering.jl")
using .JuliaLowering
using JuliaSyntax
const SyntaxTree = JuliaLowering.SyntaxTree

const EDITION = v"1.15"

function statement_source(code, st)
    # JuliaSyntax source ranges are byte offsets; use source text via the node.
    src = JuliaSyntax.sourcefile(st)
    rng = JuliaSyntax.byte_range(st)
    code[first(rng):last(rng)]
end

function main(out_path, list_path)
    files = filter(!isempty, readlines(list_path))
    records = String[]
    mod = Module(:TestMod)
    Base.set_syntax_version(mod, EDITION)
    for path in files
        code = read(path, String)
        local st
        try
            st = JuliaSyntax.parseall(SyntaxTree, code; filename=path, version=EDITION)
        catch exc
            @warn "parse failed, skipping file" path exc
            continue
        end
        n = 0
        for child in JuliaSyntax.children(st)
            h = JuliaSyntax.head(child)
            h === :nothing && continue
            n += 1
            input = statement_source(code, child)
            rng = JuliaSyntax.byte_range(child)
            start_line = 1 + count(==('\n'), code[1:first(rng)-1])
            expected = try
                ir = JuliaLowering.lower(mod, child)
                replace(sprint(JuliaLowering.print_ir, ir), string(mod) => "TestMod")
            catch exc
                "LOWER_ERROR: " * sprint(showerror, exc)
            end
            fields = [
                basename(path) * "#stmt" * string(n),
                string(n), "-", base64encode(""),
                base64encode(string(h)),
                base64encode(""),
                base64encode(input),
                base64encode(strip(expected)),
                string(start_line),
                path,
            ]
            push!(records, join(fields, "\t"))
        end
    end
    write(out_path, join(records, "\n") * "\n")
    println("recorded $(length(records)) statements from $(length(files)) files -> $out_path")
end

main(ARGS[1], ARGS[2])
