///|
#warnings("-unused_value")
fn read_cached_symbols(
  _root : String,
  _hash : String,
  _source_length : Int32,
) -> DocumentSymbols? {
  None
}

///|
#warnings("-unused_value")
fn write_cached_symbols(
  _root : String,
  _hash : String,
  _text : String,
  _symbols : DocumentSymbols,
) -> Unit {

}
