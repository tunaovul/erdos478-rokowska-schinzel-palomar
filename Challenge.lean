module

public import Mathlib

/-!
# The Rokowska–Schinzel theorem on distinct factorials mod `p` (Erdős Problem #478): statement

Let `A_p` be the set of residues `k! mod p` for `1 ≤ k < p`. Erdős Problem #478 asks whether
`|A_p| ~ (1 - 1/e) p`; it is open. Wilson's theorem gives `|A_p| ≤ p - 2`, with equality exactly
when `2!, 3!, …, (p-1)!` are pairwise distinct mod `p`. Rokowska and Schinzel
(Elem. Math. 15 (1960), 84–85) showed that a prime `p > 5` with this property satisfies
`p ≡ 5 (mod 8)` and that the one nonzero residue these factorials miss is `-((p-1)/2)!`; in a
remark after the proof they add that `5` is not a square and `-23` is a square mod `p`.

`Erdos478RS.erdos_478_rokowska_schinzel` states all four conclusions: if `p > 5` is prime and
`2!, …, (p-1)!` are pairwise distinct mod `p`, then `p ≡ 5 (mod 8)`, `5` is not a square mod `p`,
`-23` is a square mod `p`, and a nonzero residue is missed by all of `2!, …, (p-1)!` exactly when
it equals `-((p-1)/2)!`.

## Conventions

* The hypothesis says that `k ↦ k! mod p` is injective on `{2, …, p - 1}`. `1!` is excluded
  because `(p-2)! ≡ 1 = 1!` (Wilson), so with `1!` the hypothesis never holds.
* Since `p > 5`, `¬ IsSquare (5 : ZMod p)` is the Legendre symbol condition `(5/p) = -1`. Since
  `p ≡ 5 (mod 8)` rules out `p = 23`, `IsSquare (-23 : ZMod p)` is `(-23/p) = 1`. The division
  `(p - 1) / 2` is exact because `p` is odd.
* `p = 5` is excluded. There `2!, 3!, 4!` are distinct, `5 % 8 = 5` and the missing residue is
  `3 = -(2!)`, but `5 = 0` is a square and `-23 = 2` is not. `p = 7` fails the hypothesis
  (`3! ≡ 6!`).
* No prime `p > 5` with the property is known: there is none below `10^11` (Trudgian below `10^9`,
  then Andrejić and Tatarevic). So the theorem constrains a conjecturally empty set. It is not
  vacuous in Lean, since the hypothesis is not known to be false.
* The type of `erdos_478_rokowska_schinzel` is, byte for byte, the body of the proposition
  `Erdos478RS.statement` in `Erdos478RS/Statement.lean`, which the proof development proves
  (`Erdos478RS.rokowska_schinzel : Erdos478RS.statement`). formal-conjectures states only the open
  question of Erdős Problem #478 and has no declaration for this theorem.
-/

@[expose] public section

namespace Erdos478RS

/-- **Rokowska–Schinzel** (Elem. Math. 15 (1960), the theorem and the remark after its proof). If
`p > 5` is prime and `2!, 3!, …, (p-1)!` are pairwise distinct mod `p`, then `p ≡ 5 (mod 8)`, `5`
is not a square mod `p`, `-23` is a square mod `p`, and the one nonzero residue not of the form
`k!` with `2 ≤ k ≤ p - 1` is `-((p-1)/2)!`. -/
theorem erdos_478_rokowska_schinzel :
  ∀ p : ℕ, p.Prime → 5 < p →
    Set.InjOn (fun k : ℕ => (k.factorial : ZMod p)) (Set.Icc 2 (p - 1)) →
      p % 8 = 5 ∧ ¬ IsSquare (5 : ZMod p) ∧ IsSquare (-23 : ZMod p) ∧
      ∀ x : ZMod p, x ≠ 0 →
        ((∀ k ∈ Finset.Icc 2 (p - 1), (k.factorial : ZMod p) ≠ x) ↔
          x = -(((p - 1) / 2).factorial : ZMod p)) := by
  sorry

end Erdos478RS
