module

public import Erdos478RS

/-!
# The Rokowska–Schinzel theorem on distinct factorials mod `p` (Erdős Problem #478): proof

The proof development is in `Erdos478RS/`, and `Erdos478RS/Proof.lean` proves
`Erdos478RS.rokowska_schinzel : Erdos478RS.statement`. The type of
`Erdos478RS.erdos_478_rokowska_schinzel` below is the body of `Erdos478RS.statement`
(`Erdos478RS/Statement.lean`), so the proof is that theorem.

Comparator checks that `Erdos478RS.erdos_478_rokowska_schinzel` has the same type here as in
`Challenge.lean`, that the definitions it uses agree, and that the proof uses only `propext`,
`Classical.choice` and `Quot.sound`.
-/

public section

namespace Erdos478RS

/-- **The Rokowska–Schinzel theorem.** See `Challenge.lean`. -/
theorem erdos_478_rokowska_schinzel :
  ∀ p : ℕ, p.Prime → 5 < p →
    Set.InjOn (fun k : ℕ => (k.factorial : ZMod p)) (Set.Icc 2 (p - 1)) →
      p % 8 = 5 ∧ ¬ IsSquare (5 : ZMod p) ∧ IsSquare (-23 : ZMod p) ∧
      ∀ x : ZMod p, x ≠ 0 →
        ((∀ k ∈ Finset.Icc 2 (p - 1), (k.factorial : ZMod p) ≠ x) ↔
          x = -(((p - 1) / 2).factorial : ZMod p)) :=
  rokowska_schinzel

end Erdos478RS
