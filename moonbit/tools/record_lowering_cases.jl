# Record official JuliaLowering IR test cases as JSONL for MoonBit diffing.
#
# Usage (from JuliaSyntax root):
#     julia --project=. moonbit/tools/record_lowering_cases.jl <out.tsv>
#
# Reads the golden cases from ../JuliaLowering/test/*_ir.jl using the same
# parser/module setup as JuliaLowering's own test utils.  Output is one record
# per line with tab-separated Base64 fields (no JSON dependency):
#   file index flags method_filter b64(description) b64(preamble) b64(input) b64(expected)
# flags: e=expect_error, b=broken (comma separated, "-" when none).
using Base64

const JL_ROOT = normpath(joinpath(@__DIR__, "..", "..", "..", "JuliaLowering"))
const TEST_DIR = joinpath(JL_ROOT, "test")

# Load JuliaLowering from the pinned Julia source tree (the JuliaSyntax
# project itself only provides the parser).
include(joinpath(JL_ROOT, "src", "JuliaLowering.jl"))
using .JuliaLowering
using JuliaSyntax

# IR case parser, copied verbatim from JuliaLowering/test/utils.jl (the
# read/match helpers are pure string processing; including utils.jl itself
# drags in Test/REPL and package resolution).
function match_ir_test_case(case_str)
    m = match(r"(^#(?:.|\n)*?)^([^#](?:.|\n)*)"m, strip(case_str))
    if isnothing(m)
        error("Malformatted IR test case:\n$(repr(case_str))")
    end
    description = uncomment_description(m[1])
    inout = split(m[2], r"#----*")
    input, output = length(inout) == 2 ? inout          :
                    length(inout) == 1 ? (inout[1], "") :
                    error("Too many sections in IR test case")
    expect_error = startswith(description, "Error")
    is_broken = startswith(description, "FIXME")
    method_filter = begin
        mf = match(r"\[method_filter: *(.*)\]", description)
        isnothing(mf) ? nothing : strip(mf[1])
    end
    (; expect_error=expect_error, is_broken=is_broken,
     description=strip(description),
     method_filter=method_filter,
     input=strip(input), output=strip(output))
end

uncomment_description(desc) = replace(desc, r"^# ?"m => "")

function read_ir_test_cases(filename)
    str = read(filename, String)
    parts = split(str, r"#\*+")
    if length(parts) == 2
        preamble_str = strip(parts[1])
        cases_str = parts[2]
    else
        preamble_str = ""
        cases_str = only(parts)
    end
    (preamble_str,
     [match_ir_test_case(s) for s in split(cases_str, r"######*") if strip(s) != ""])
end

b64(s) = base64encode(s)

function main(out_path)
    records = String[]
    for filename in sort(readdir(TEST_DIR))
        endswith(filename, "_ir.jl") || continue
        path = joinpath(TEST_DIR, filename)
        preamble, cases = read_ir_test_cases(path)
        for (i, case) in enumerate(cases)
            flags = String[]
            case.expect_error && push!(flags, "e")
            case.is_broken && push!(flags, "b")
            mf = case.method_filter === nothing ? "" : case.method_filter
            fields = [
                filename,
                string(i),
                isempty(flags) ? "-" : join(flags, ","),
                b64(mf),
                b64(case.description),
                b64(preamble),
                b64(case.input),
                b64(case.output),
            ]
            push!(records, join(fields, "\t"))
        end
    end
    mkpath(dirname(out_path))
    write(out_path, join(records, "\n") * "\n")
    nbroken = count(r -> occursin("\tb\t", r) || occursin("\te,b\t", r), records)
    println("recorded $(length(records)) cases ($nbroken broken/FIXME) -> $out_path")
end

main(ARGS[1])
