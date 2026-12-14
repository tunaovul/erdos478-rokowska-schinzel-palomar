module

public import Erdos478RS.Statement
public import Erdos478RS.Cubic
public import Erdos478RS.Proof

/-!
# Rokowska–Schinzel on distinct factorials mod `p` (Erdős #478)

`Erdos478RS.statement` says that if `p > 5` is prime and `2!, …, (p-1)!` are distinct mod `p`,
then `p ≡ 5 (mod 8)`, `5` is not a square mod `p`, `-23` is a square mod `p`, and the only nonzero
residue missed by these factorials is `-((p-1)/2)!`. `Erdos478RS.rokowska_schinzel` is its proof.
-/
