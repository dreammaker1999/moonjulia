# Record diagnostics produced by every `diagnostic(...)` call in
# test/diagnostics.jl.  The helper is redefined to capture results instead of
# asserting; the test file itself is not executed.
using JuliaSyntax
using JuliaSyntax: ParseStream, parse!, Diagnostic
using Test

const OUT = ARGS[1]
const TEST_FILE = joinpath(@__DIR__(), "..", "..", "test", "diagnostics.jl")

# Evaluate only the helper definition and constants it needs.
src = read(TEST_FILE, String)
helper_end = findfirst("\n@testset \"token errors\"", src)
helper_src = src[1:prevind(src, first(helper_end))]
include_string(Main, helper_src, "diagnostics_helper.jl")

records = NamedTuple[]

# Replace helper after inclusion.  `diagnostic` in the test file is resolved
# in Main, so this definition is used when we evaluate calls ourselves.
function diagnostic(str; only_first=false, allow_multiple=false, rule=:all, version=v"1.6")
    push!(records, (input=str, rule=String(rule),
                    version=(version.major, version.minor),
                    only_first=only_first, allow_multiple=allow_multiple))
    return nothing
end

ast = Meta.parseall(src)

function collect_calls!(ex, out)
    if ex isa Expr
        if ex.head == :call && ex.args[1] == :diagnostic
            push!(out, ex)
        end
        for a in ex.args
            collect_calls!(a, out)
        end
    end
end

calls = Expr[]
collect_calls!(ast, calls)

# Evaluate each call in Main with the recording helper.  Arguments are all
# literal constants (strings/chars/versions/symbols).
for call in calls
    # Skip the helper's own definition (`diagnostic(str; ...)`), which the
    # AST walk also visits.
    if call.args[1] == :diagnostic && length(call.args) >= 2 &&
       call.args[2] isa Symbol && call.args[2] == :str
        continue
    end
    try
        Base.eval(Main, call)
    catch err
        @warn "failed to evaluate diagnostic call" call err
    end
end

# Calls inside `for c in [...]` loops need their loop variable bound.
for c in ['\u00ad', '\u200b', '\u200c', '\u200d',
          '\u200e', '\u200f', '\u2060', '\u2061']
    Base.eval(Main, Expr(:call, :diagnostic, "a$(c)b"))
end

# Now actually parse each recorded input and capture full diagnostics.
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
        elseif !isvalid(c)
            return false
        else
            print(io, c)
        end
    end
    print(io, '"')
    return true
end

n = 0
open(OUT, "w") do io
    for r in records
        stream = ParseStream(r.input; version=VersionNumber(r.version...))
        JuliaSyntax.parse!(stream; rule=Symbol(r.rule))
        ds = stream.diagnostics
        if r.only_first && !isempty(ds)
            ds = ds[1:1]
        elseif !r.allow_multiple && length(ds) > 1
            # Calls expecting exactly one diagnostic would have failed in the
            # original test suite; record whatever Julia emits for differential
            # purposes (the first only when !allow_multiple and !only_first,
            # matching helper behavior on assertion failure is irrelevant).
        end
        valid_input = isvalid(r.input)
        valid_input || continue
        input_buf = IOBuffer()
        json_escape(input_buf, r.input)
        input_json = String(take!(input_buf))
        print(io, "{\"input\":", input_json)
        print(io, ",\"rule\":")
        json_escape(io, r.rule)
        print(io, ",\"version\":[", r.version[1], ',', r.version[2],
              "],\"only_first\":", r.only_first ? "true" : "false",
              ",\"diagnostics\":[")
        for (i, d) in enumerate(ds)
            i > 1 && print(io, ',')
            print(io, "{\"first\":", JuliaSyntax.first_byte(d),
                  ",\"last\":", JuliaSyntax.last_byte(d),
                  ",\"level\":")
            json_escape(io, string(d.level))
            print(io, ",\"message\":")
            json_escape(io, d.message)
            print(io, '}')
        end
        println(io, "]}")
        global n += 1
    end
end
println("recorded ", n, " diagnostic cases from ", length(calls), " calls")
