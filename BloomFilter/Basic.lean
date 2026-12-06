/-!
# Bloom filters: types and executable operations

A filter of width `m` is modelled as a function `Fin m → Bool`; a hash family
is a list of functions into `Fin m`. This file owns `Bits`, `Hashes`, `empty`,
`positions`, `insert`, `query`, `build`, and `merge`.
-/

namespace BloomFilter

end BloomFilter
