module

public import Mathlib

/-!
# Rokowska–Schinzel on distinct factorials mod `p` (the solved part of Erdős #478)

If `p > 5` is prime and `2!, 3!, …, (p-1)!` are pairwise distinct mod `p`, then `p ≡ 5 (mod 8)`,
`5` is not a square mod `p`, `-23` is a square mod `p`, and the one nonzero residue that is not of
the form `k!` with `2 ≤ k ≤ p-1` is `-((p-1)/2)!`.

google-deepmind/formal-conjectures (commit 54914c8e4fcb429392af49d784274db329ae9feb,
`FormalConjectures/ErdosProblems/478.lean`) states only the open asymptotic question `erdos_478`
and cites this result as [RoSc60]. The statement below uses Mathlib only.

Edge cases:
* `1!` is excluded because `(p-2)! ≡ 1 = 1!` (Wilson), so with `1!` the hypothesis never holds.
* `p = 5` is excluded. There `2!, 3!, 4!` are distinct, `5 % 8 = 5` and the missing residue is
  `3 = -(2!)`, but `5 = 0` is a square and `-23 = 2` is not.
* `p = 7` fails the hypothesis (`3! ≡ 6!`).
* No such prime exists below `10^11` (Trudgian below `10^9`, then Andrejić and Tatarevic), so the
  theorem constrains a conjecturally empty set. It is not vacuous in Lean, since the hypothesis is
  not known to be false.

## References

* B. Rokowska and A. Schinzel, *Sur un problème de M. Erdös*, Elem. Math. 15 (1960), 84–85.
  The residue and `mod 8` conclusions are its theorem, the conditions on `5` and `-23` are the
  remark after the proof.
-/

@[expose] public section

namespace Erdos478RS

def statement : Prop :=
  ∀ p : ℕ, p.Prime → 5 < p →
    Set.InjOn (fun k : ℕ => (k.factorial : ZMod p)) (Set.Icc 2 (p - 1)) →
      p % 8 = 5 ∧ ¬ IsSquare (5 : ZMod p) ∧ IsSquare (-23 : ZMod p) ∧
      ∀ x : ZMod p, x ≠ 0 →
        ((∀ k ∈ Finset.Icc 2 (p - 1), (k.factorial : ZMod p) ≠ x) ↔
          x = -(((p - 1) / 2).factorial : ZMod p))

end Erdos478RS
