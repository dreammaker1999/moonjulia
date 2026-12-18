# Record IRCode immediately after `CC: SLOT2REG` for MoonBit diffing.
#
# Usage (from JuliaSyntax root):
#   julia --project=. moonbit/tools/record_ircode_cases.jl <cases.tsv> <out.b64>
#
# The TSV is the same 11-column layout used by inference cases. Only unique
# method definitions are currently supported by the direct OptimizationState
# setup. Cases outside the MoonBit single-basic-block subset are marked
# UNSUPPORTED in both outputs by the runner where possible.
using Base64

include(joinpath(@__DIR__, "record_codeinfo_cases.jl"))
const C = Base.Compiler

function parse_source(input)
    JuliaSyntax.parsestmt(JuliaLowering.SyntaxTree, input;
        version=VersionNumber(JuliaLowering.JL_NEW_EDITION))
end

function meaningful_statements(st)
    JuliaSyntax.head(st) === :toplevel || return [st]
    filter(c -> JuliaSyntax.head(c) !== :nothing, JuliaSyntax.children(st))
end

function last_source(st)
    meaningful_statements(st)[end]
end

function method_codeinfo!(lowered)
    nodes = Any[]
    collect_codeinfos!(lowered, nodes)
    method_nodes = filter(nodes) do node
        slots = JuliaSyntax.children(node)[1].value
        slots isa Vector{JuliaLowering.Slot} &&
            any(slot.kind == :argument for slot in slots)
    end
    length(method_nodes) == 1 || error("expected one method, got $(length(method_nodes))")
    node = method_nodes[1]
    JuliaLowering.add_debuginfo!(node)
    JuliaLowering.to_code_info(node)
end

function signature_argument_types(mod, st)
    sig = JuliaSyntax.head(st) === :function ? JuliaSyntax.children(st)[1] : st[1]
    JuliaSyntax.head(sig) === :call || error("expected function call signature")
    result = Type[]
    for arg in JuliaSyntax.children(sig)[2:end]
        if JuliaSyntax.head(arg) === :(::)
            push!(result, Core.eval(mod, JuliaLowering.est_to_expr(arg[2])))
        else
            push!(result, Any)
        end
    end
    result
end

function infer_for_optimization!(ci, f, argtypes)
    m = which(f, argtypes)
    mi = C.specialize_method(m, Tuple{typeof(f), argtypes...}, Core.svec())
    interp = C.NativeInterpreter()
    result = C.InferenceResult(mi, Any[Core.Const(f), argtypes...], nothing)
    frame = C.InferenceState(result, ci, :no, interp)
    frame === nothing && error("could not construct inference state")
    C.typeinf(interp, frame)
    return C.OptimizationState(frame, interp)
end

function fmt_ircode(io, ir)
    println(io, "IRCODE args=", length(ir.argtypes))
    for i in 1:length(ir.stmts)
        print(io, "ssa ", i, ' ')
        fmt_value(io, ir.stmts[i][:stmt])
        println(io)
    end
    for i in 1:length(ir.new_nodes.stmts)
        print(io, "new ssa ", length(ir.stmts) + i, ' ')
        fmt_value(io, ir.new_nodes.stmts[i][:stmt])
        println(io)
    end
end

function main()
    cases_path, out_path = ARGS[1:2]
    results = String[]
    for (case_index, line) in enumerate(eachline(cases_path))
        isempty(strip(line)) && continue
        fields = split(line, '\t')
        input = base64decode(fields[7]) |> String
        preamble = length(fields) >= 6 ? base64decode(fields[6]) |> String : ""
        argtext = length(fields) >= 11 ? strip(fields[11]) : ""
        text = ""
        try
            mod = Module(Symbol("IRCodeCase_", case_index))
            Base.set_syntax_version(mod, JuliaLowering.JL_NEW_EDITION)
            Base.eval(mod, :(const JuliaLowering = $JuliaLowering))
            if !isempty(preamble)
                for st in meaningful_statements(parse_source(preamble))
                    JuliaLowering.eval(mod, st)
                end
            end
            st = last_source(parse_source(input))
            lowered = JuliaLowering.lower(mod, st)
            ci = method_codeinfo!(lowered)
            f = JuliaLowering.eval(mod, last_source(parse_source(input)))
            argtypes = isempty(argtext) ? signature_argument_types(mod, st) :
                Any[Core.eval(mod, Meta.parse(strip(t))) for t in split(argtext, ',')]
            sv = infer_for_optimization!(ci, f, argtypes)
            ir = C.convert_to_ircode!(ci, sv)
            ir = C.slot2reg(ir, ci, sv)
            io = IOBuffer()
            println(io, "METHOD BEGIN")
            fmt_ircode(io, ir)
            println(io, "METHOD END")
            text = String(take!(io))
        catch e
            text = "ORACLE_ERROR: " * sprint(showerror, e)
        end
        push!(results, base64encode(text))
    end
    write(out_path, join(results, '\n') * '\n')
    println("recorded ", length(results), " IRCode cases -> ", out_path)
end

if abspath(PROGRAM_FILE) == @__FILE__
    main()
end
