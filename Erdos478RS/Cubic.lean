module

public import Mathlib

/-!
# A cubic without roots over `𝔽_p` has square discriminant (special case `X³ - X - 1`)

If `z³ - z - 1` has no root in `ZMod p`, then `-23` (its discriminant) is a square mod `p`.
Proof: take a root `a` in the algebraic closure; `a, a^p, a^(p²)` are the three roots, the product
of their differences is fixed by Frobenius, hence lies in `ZMod p`, and its square is `-23`.
-/

@[expose] public section

namespace Erdos478RS

open Polynomial

theorem isSquare_neg23_of_no_root (p : ℕ) [Fact p.Prime]
    (h : ∀ z : ZMod p, z ^ 3 - z - 1 ≠ 0) : IsSquare (-23 : ZMod p) := by
  let K := AlgebraicClosure (ZMod p)
  -- elements fixed by Frobenius come from `ZMod p`
  have frob : ∀ t : K, t ^ p = t → ∃ z : ZMod p, algebraMap (ZMod p) K z = t := by
    intro t ht
    have h1 : t ∈ (⊥ : Subfield K) := (Subfield.mem_bot_iff_pow_eq_self K p).2 ht
    obtain ⟨n, hn⟩ := (mem_bot_iff_intCast p K).1 h1
    exact ⟨(n : ZMod p), by rw [map_intCast]; exact hn⟩
  have inj : Function.Injective (algebraMap (ZMod p) K) := (algebraMap (ZMod p) K).injective
  -- no root of the cubic is fixed by Frobenius
  have noroot : ∀ t : K, t ^ 3 - t - 1 = 0 → t ^ p ≠ t := by
    intro t ht htp
    obtain ⟨z, rfl⟩ := frob t htp
    apply h z
    apply inj
    simpa using ht
  -- Frobenius maps roots to roots
  have frobroot : ∀ t : K, t ^ 3 - t - 1 = 0 → (t ^ p) ^ 3 - t ^ p - 1 = 0 := by
    intro t ht
    have := congrArg (frobenius K p) ht
    rw [map_sub, map_sub, map_pow, map_one, map_zero, frobenius_def] at this
    exact this
  obtain ⟨a, ha⟩ : ∃ a : K, a ^ 3 - a - 1 = 0 := by
    have hdeg : (X ^ 3 - X - 1 : K[X]).natDegree = 3 := by compute_degree!
    have hne : (X ^ 3 - X - 1 : K[X]).degree ≠ 0 := by
      intro h0
      have := natDegree_eq_of_degree_eq_some h0
      rw [hdeg] at this
      exact absurd this (by norm_num)
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_root _ hne
    exact ⟨a, by simpa [IsRoot] using ha⟩
  obtain ⟨b, hbdef⟩ : ∃ b : K, b = a ^ p := ⟨_, rfl⟩
  have hb : b ^ 3 - b - 1 = 0 := by rw [hbdef]; exact frobroot a ha
  have hab : b ≠ a := by rw [hbdef]; exact noroot a ha
  have q : b ^ 2 + a * b + a ^ 2 - 1 = 0 := by
    have : (b - a) * (b ^ 2 + a * b + a ^ 2 - 1) = 0 := by linear_combination hb - ha
    rcases mul_eq_zero.1 this with h1 | h1
    · exact absurd (sub_eq_zero.1 h1) hab
    · exact h1
  obtain ⟨c, hcdef⟩ : ∃ c : K, c = -a - b := ⟨_, rfl⟩
  have hc : c ^ 3 - c - 1 = 0 := by
    rw [hcdef]; linear_combination 2 * ha - hb - 3 * a * q
  have e1 : a + b + c = 0 := by rw [hcdef]; ring
  have e2 : a * b + b * c + c * a = -1 := by rw [hcdef]; linear_combination -q
  have e3 : a * b * c = 1 := by rw [hcdef]; linear_combination ha - a * q
  obtain ⟨d, hddef⟩ : ∃ d : K, d = b ^ p := ⟨_, rfl⟩
  have hd : d ^ 3 - d - 1 = 0 := by rw [hddef]; exact frobroot b hb
  have hdb : d ≠ b := by rw [hddef]; exact noroot b hb
  have hprod : (d - b) * ((d - a) * (d - c)) = 0 := by
    linear_combination hd - d ^ 2 * e1 + d * e2 - e3
  have hcp : c ^ p = -b - d := by
    have := congrArg (frobenius K p) hcdef
    rw [map_sub, map_neg] at this
    simp only [frobenius_def] at this
    rw [← hbdef, ← hddef] at this
    exact this
  rcases mul_eq_zero.1 hprod with h1 | h1
  · exact absurd (sub_eq_zero.1 h1) hdb
  rcases mul_eq_zero.1 h1 with h2 | h2
  · -- `b^p = a`: then `c` is fixed by Frobenius, impossible
    have hda : d = a := sub_eq_zero.1 h2
    exfalso
    apply noroot c hc
    rw [hcp, hda, hcdef]; ring
  · -- `b^p = c`: the product of differences is fixed by Frobenius
    have hdc : d = c := sub_eq_zero.1 h2
    have hca : c ^ p = a := by rw [hcp, hdc, hcdef]; ring
    have hδ : ((a - b) * (b - c) * (c - a)) ^ p = (a - b) * (b - c) * (c - a) := by
      have : (frobenius K p) ((a - b) * (b - c) * (c - a))
          = (frobenius K p a - frobenius K p b) * (frobenius K p b - frobenius K p c)
            * (frobenius K p c - frobenius K p a) := by
        simp only [map_mul, map_sub]
      simp only [frobenius_def] at this
      rw [← hbdef, ← hddef, hdc, hca] at this
      rw [this]; ring
    obtain ⟨z, hz⟩ := frob _ hδ
    refine ⟨z, ?_⟩
    apply inj
    have hsq : ((a - b) * (b - c) * (c - a)) ^ 2 = -23 := by
      have id : ((a - b) * (b - c) * (c - a)) ^ 2
          = (a + b + c) ^ 2 * (a * b + b * c + c * a) ^ 2 - 4 * (a * b + b * c + c * a) ^ 3
            - 4 * (a + b + c) ^ 3 * (a * b * c)
            + 18 * (a + b + c) * (a * b + b * c + c * a) * (a * b * c)
            - 27 * (a * b * c) ^ 2 := by ring
      rw [id, e1, e2, e3]; norm_num
    rw [map_mul, hz, ← sq, hsq, map_neg, map_ofNat]
