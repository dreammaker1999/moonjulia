# Usage: julia --project=. tools/oracle_tokens.jl file.jl
using JuliaSyntax
using JuliaSyntax.Tokenize

path = ARGS[1]
bytes = read(path)
io = IOBuffer(bytes)
for t in Tokenize.tokenize(io)
    k = JuliaSyntax.kind(t)
    name = string(k)
    prec = Int(t.op_precedence)
    a = t.startbyte
    b = t.endbyte + 1
    text = a < b ? String(bytes[a+1:b]) : ""
    text = replace(text, "\\" => "\\\\", "\n" => "\\n", "\r" => "\\r", "\t" => "\\t")
    println("$a\t$b\t$name\t$prec\t$text")
end
