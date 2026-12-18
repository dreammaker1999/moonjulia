# Record Expr representations for every parseatom/parsestmt/parseall call in
# test/expr.jl whose arguments are literals.  Both conversion methods
# (`Expr(parseX(SyntaxNode))` and `parseX(Expr)`) are exercised by the original
# testset; this recorder uses the direct `parseX(Expr)` entry point.
using JuliaSyntax

const OUT = ARGS[1]
const TEST_FILE = joinpath(@__DIR__(), "..", "..", "test", "expr.jl")
src = read(TEST_FILE, String)
ast = Meta.parseall(src)

records = Any[]

function collect!(ex)
    if ex isa Expr
        if ex.head == :call && length(ex.args) >= 2 &&
           ex.args[1] in (:parseatom, :parsestmt, :parseall)
            push!(records, ex)
        end
        for a in ex.args
            collect!(a)
        end
    end
end
collect!(ast)

function json_escape(io, s)
    print(io, '"')
    for c in s
        if c == '"'; print(io, "\\\"")
        elseif c == '\\'; print(io, "\\\\")
        elseif c == '\n'; print(io, "\\n")
        elseif c == '\r'; print(io, "\\r")
        elseif c == '\t'; print(io, "\\t")
        elseif c < '\x20'
            print(io, "\\u", lpad(string(UInt32(c), base=16), 4, '0'))
        else
            print(io, c)
        end
    end
    print(io, '"')
end

# Evaluate literal keyword/positional arguments by simply evaluating the call
# with the function bound to the matching JuliaSyntax entry point.
const PARSE_FN = Dict(
    :parseatom => JuliaSyntax.parseatom,
    :parsestmt => JuliaSyntax.parsestmt,
    :parseall => JuliaSyntax.parseall,
)

n = 0

# Compact deterministic representation of Core.Expr values:
#   Expr(h, args...)      => ["expr", h, ...]
#   Symbol                => ["sym", name]
#   QuoteNode(x)          => ["quote", x]
#   LineNumberNode(l, f)  => ["line", l, filename-or-nothing]
#   GlobalRef(m, n)       => ["globalref", module-string, name]
#   literals              => ["lit", type-tag, value]
function expr_repr(io, x)
    if x isa Expr
        print(io, "[\"expr\",")
        json_escape(io, string(x.head))
        for a in x.args
            print(io, ',')
            expr_repr(io, a)
        end
        print(io, ']')
    elseif x isa Symbol
        print(io, "[\"sym\",")
        json_escape(io, string(x))
        print(io, ']')
    elseif x isa QuoteNode
        print(io, "[\"quotenode\",")
        expr_repr(io, x.value)
        print(io, ']')
    elseif x isa LineNumberNode
        print(io, "[\"line\",", x.line, ',')
        if x.file === nothing
            print(io, "null")
        else
            json_escape(io, string(x.file))
        end
        print(io, ']')
    elseif x isa GlobalRef
        print(io, "[\"globalref\",")
        json_escape(io, string(x.mod))
        print(io, ',')
        json_escape(io, string(x.name))
        print(io, ']')
    elseif x isa String
        print(io, "[\"string\",")
        json_escape(io, x)
        print(io, ']')
    elseif x isa Bool
        print(io, "[\"bool\",", x ? "true" : "false", ']')
    elseif x isa Integer
        print(io, "[\"int\",", string(x), ',')
        json_escape(io, string(typeof(x)))
        print(io, ']')
    elseif x isa AbstractFloat
        print(io, "[\"float\",")
        json_escape(io, repr(x))
        print(io, ',')
        json_escape(io, string(typeof(x)))
        print(io, ']')
    elseif x isa Char
        print(io, "[\"char\",")
        json_escape(io, string(x))
        print(io, ']')
    elseif x isa Nothing
        print(io, "[\"nothing\"]")
    else
        print(io, "[\"unknown\",")
        json_escape(io, repr(x))
        print(io, ']')
    end
end

open(OUT, "w") do io
    for call in records
        name = call.args[1]
        # Only calls of the form parseX("literal"; kws...) are statically
        # reproducible.
        length(call.args) >= 2 || continue
        input_arg = call.args[2]
        input = nothing
        if input_arg isa AbstractString
            input = input_arg
        elseif input_arg isa Expr && input_arg.head == :macrocall
            # multiline string literal
            try
                input = Base.eval(Main, input_arg)
            catch
            end
        end
        input === nothing && continue
        kws = NamedTuple()
        ok = true
        for a in call.args[3:end]
            if a isa Expr && a.head == :kw
                key = a.args[1]
                try
                    val = Base.eval(Main, a.args[2])
                    kws = merge(kws, NamedTuple{(key,)}((val,)))
                catch
                    ok = false
                end
            elseif a isa Expr && a.head == :parameters
                for kw in a.args
                    if kw isa Expr && kw.head == :kw
                        try
                            val = Base.eval(Main, kw.args[2])
                            kws = merge(kws, NamedTuple{(kw.args[1],)}((val,)))
                        catch
                            ok = false
                        end
                    end
                end
            end
        end
        ok || continue
        try
            ex = PARSE_FN[name](Expr, input; kws...)
            print(io, "{\"rule\":")
            json_escape(io, String(name))
            print(io, ",\"input\":")
            json_escape(io, input)
            print(io, ",\"version\":")
            v = get(kws, :version, v"1.6")
            print(io, '[', v.major, ',', v.minor, ']')
            print(io, ",\"expr\":")
            expr_repr(io, ex)
            println(io, "}")
            global n += 1
        catch err
            # Error-recovery tests may throw for malformed input; they are
            # covered by the diagnostics corpus.
            @debug "skipping throwing case" name input err
        end
    end
end
println("recorded ", n, " expr cases from ", length(records), " calls")
