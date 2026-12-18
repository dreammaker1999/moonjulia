///|
fn main {
  let args = @env.args()
  if args.length() < 2 {
    return
  }
  let path = args[args.length() - 1]
  let text = @fs.read_file_to_string(path) catch { _ => return }
  let fast = @jl.build_fast_tree(text)
  println("OK \{if fast.ok { 1 } else { 0 }}")
  match fast.root {
    Some(root) => println(root.to_sexpr())
    None => println("NONE")
  }
}
