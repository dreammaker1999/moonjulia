# Record inferred types on the exact JuliaLowering CodeInfo used by MoonBit.
#
# Usage (from JuliaSyntax root):
#   julia --project=. moonbit/tools/record_inference_cases.jl <cases.tsv> <out.b64>
#
# Input uses the lowering TSV layout. Column 11 is a comma-separated list of
# argument types excluding #self#. Column 8 is unused and may be empty.
using Base64

const JL_ROOT = normpath(joinpath(@__DIR__, "..", "..", "..", "JuliaLowering"))
include(joinpath(JL_ROOT, "src", "JuliaLowering.jl"))
using .JuliaLowering
using JuliaSyntax
const C = Base.Compiler

function read_cases(path)
    result = NamedTuple[]
    for line in eachline(path)
        isempty(strip(line)) && continue
        f = split(line, '\t')
        length(f) < 11 && error("inference case requires argument types in column 11")
        dec(s) = base64decode(s) |> String
        push!(result, (; file=f[1], index=parse(Int, f[2]), flags=f[3],
            description=dec(f[5]), preamble=dec(f[6]), input=dec(f[7]),
            argument_types=strip(f[11])))
    end
    result
end

function parse_case(input)
    JuliaSyntax.parsestmt(JuliaLowering.SyntaxTree, input;
        version=VersionNumber(JuliaLowering.JL_NEW_EDITION))
end

function last_expr(st)
    JuliaSyntax.head(st) === :toplevel || return st
    kids = JuliaSyntax.children(st)
    meaningful = filter(c -> JuliaSyntax.head(c) !== :nothing, kids)
    isempty(meaningful) && return st
    result = meaningful[end]
    JuliaSyntax.head(result) === :toplevel ? st : result
end

function collect_codeinfos!(st, out, seen=Set{UInt}())
    oid = objectid(st)
    oid in seen && return
    push!(seen, oid)
    if JuliaSyntax.head(st) === :code_info && JuliaSyntax.numchildren(st) > 0
        first = JuliaSyntax.children(st)[1]
        if first.value isa Vector{JuliaLowering.Slot}
            push!(out, st)
        end
    end
    for c in JuliaSyntax.children(st)
        collect_codeinfos!(c, out, seen)
    end
end

function eval_argument_types(mod, text)
    isempty(text) && return Type[]
    Any[Core.eval(mod, Meta.parse(strip(t))) for t in split(text, ',')]
end

function inference_type_name(@nospecialize(t))
    t isa Core.Const && return "Const"
    if t isa Union
        return "Union{" * join(sort(inference_type_name.(Base.uniontypes(t))), ", ") * "}"
    end
    if t isa Core.Compiler.PartialStruct
        return "Core.PartialStruct(" * inference_type_name(t.typ) * ")"
    end
    return string(t)
end

function format_inference(ci)
    io = IOBuffer()
    println(io, "METHOD BEGIN")
    println(io, "INFER ret=", inference_type_name(ci.rettype))
    for (i, t) in enumerate(ci.ssavaluetypes)
        println(io, "ssa ", i, ' ', inference_type_name(t))
    end
    println(io, "METHOD END")
    String(take!(io))
end

function infer_method_ci!(ci, f, argtypes)
    m = which(f, argtypes)
    mi = C.specialize_method(m, Tuple{typeof(f), argtypes...}, Core.svec())
    interp = C.NativeInterpreter()
    result = C.InferenceResult(mi, Any[Core.Const(f), argtypes...], nothing)
    frame = C.InferenceState(result, ci, :no, interp)
    frame === nothing && error("could not construct inference state")
    C.typeinf(interp, frame)
    return frame.src
end

function main()
    cases_path, out_path = ARGS[1:2]
    cases = read_cases(cases_path)
    results = String[]
    for (case_index, c) in enumerate(cases)
        text = ""
        try
            mod = Module(Symbol("InferenceCase_", case_index))
            Base.set_syntax_version(mod, JuliaLowering.JL_NEW_EDITION)
            Base.eval(mod, :(const JuliaLowering = $JuliaLowering))
            isempty(c.preamble) || JuliaLowering.include_string(mod, c.preamble)
            # Lower before evaluating a same-named method: JuliaLowering's
            # shape and nested-node traversal depend on fresh source state.
            st = last_expr(parse_case(c.input))
            lowered = JuliaLowering.lower(mod, st)
            nodes = Any[]
            collect_codeinfos!(lowered, nodes)
            # Select method nodes from their slot metadata before calling
            # to_code_info: converting an outer thunk recursively converts and
            # mutates its nested CodeInfo nodes.
            method_nodes = filter(nodes) do node
                slots = JuliaSyntax.children(node)[1].value
                slots isa Vector{JuliaLowering.Slot} &&
                    any(slot.kind == :argument for slot in slots)
            end
            length(method_nodes) == 1 ||
                error("expected one method CodeInfo, got $(length(method_nodes))")
            node = method_nodes[1]
            JuliaLowering.add_debuginfo!(node)
            ci = JuliaLowering.to_code_info(node)
            eval_st = last_expr(parse_case(c.input))
            f = JuliaLowering.eval(mod, eval_st)
            f isa Function || error("case must evaluate to a function")
            argtypes = eval_argument_types(mod, c.argument_types)
            inferred = infer_method_ci!(ci, f, argtypes)
            text = format_inference(inferred)
        catch e
            text = "ORACLE_ERROR: " * sprint(showerror, e)
        end
        push!(results, base64encode(text))
    end
    write(out_path, join(results, '\n') * '\n')
    println("recorded ", length(results), " inference cases -> ", out_path)
end

main()
