module

public import Erdos478RS.Statement
public import Erdos478RS.Cubic

/-!
# Rokowska–Schinzel: distinct factorials mod `p`

Proof outline (found blind, from the statement alone).
* Wilson gives `k! (p-1-k)! = (-1)^(k+1)`, so with `m = (p-1)/2`: `(m!)² = (-1)^(m+1)` and
  `∏_{k<p} k! = m! ∏_{k<m} (-1)^(k+1)`.
* The factorials `2!, …, (p-1)!` are `p-2` distinct nonzero residues; exactly one nonzero residue
  `r` is missing and `r ∏ k! = ∏_{x ≠ 0} x = -1`.
* `m` odd would give `m! = ±1 = (p-2)!` or `(p-1)!`; `p ≡ 1 (mod 8)` would give `r = m!`.
  Hence `p ≡ 5 (mod 8)` and `r = -m!`.
* A root of `x(x+1) = 1` gives `(k+1)! = (k-1)!`; a root of `x(x+1)(x+2) = 1` gives
  `(k+2)! = (k-1)!`. So `5` is not a square and `y³ - y - 1` has no root, whence its discriminant
  `-23` is a square (`Cubic.lean`).
-/

@[expose] public section

open Finset Nat

namespace Erdos478RS

lemma natCast_ne_zero_of_lt {p : ℕ} (n : ℕ) (h0 : 0 < n) (hn : n < p) : (n : ZMod p) ≠ 0 := by
  intro h
  rw [ZMod.natCast_eq_zero_iff] at h
  exact absurd (Nat.le_of_dvd h0 h) (by omega)

lemma sign_prod (R : Type*) [CommRing R] (t : ℕ) :
    ∏ k ∈ range (2 * t), (-1 : R) ^ (k + 1) = (-1) ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h2 : (-1 : R) ^ (2 * t + 1) * (-1) ^ (2 * t + 1 + 1) = -1 := by
      rw [← pow_add]; exact Odd.neg_one_pow ⟨2 * t + 1, by ring⟩
    rw [show 2 * (t + 1) = 2 * t + 1 + 1 by ring, prod_range_succ, prod_range_succ, ih, mul_assoc,
      h2, pow_succ]

lemma prod_fold (R : Type*) [CommRing R] (f : ℕ → R) (m : ℕ)
    (hA : ∀ k < m, f k * f (2 * m - k) = (-1) ^ (k + 1)) :
    ∏ k ∈ range (m + (m + 1)), f k = f m * ∏ k ∈ range m, (-1 : R) ^ (k + 1) := by
  rw [prod_range_add, prod_range_succ', ← prod_range_reflect (fun k => f (m + (k + 1))) m]
  rw [show ∀ A B C : R, A * (B * C) = C * (A * B) from fun A B C => by ring, ← prod_mul_distrib]
  congr 1
  apply prod_congr rfl
  intro k hk
  rw [mem_range] at hk
  rw [show m + (m - 1 - k + 1) = 2 * m - k by omega]
  exact hA k hk

theorem rokowska_schinzel : statement := by
  intro p hp h5 inj
  have : Fact p.Prime := ⟨hp⟩
  have W : ((p - 1)! : ZMod p) = -1 := ZMod.wilsons_lemma p
  -- `(p-2)! = 1`
  have h1 : ((p - 2)! : ZMod p) = 1 := by
    have e : p - 1 = (p - 2) + 1 := by omega
    rw [e, Nat.factorial_succ] at W
    have hc : (((p - 2) + 1 : ℕ) : ZMod p) + 1 = 0 := by
      have : (((p - 2) + 1 + 1 : ℕ) : ZMod p) = 0 := by
        rw [show p - 2 + 1 + 1 = p by omega]; exact ZMod.natCast_self p
      rw [Nat.cast_add] at this; simpa using this
    rw [Nat.cast_mul] at W
    linear_combination -W + ((p - 2)! : ZMod p) * hc
  -- collisions among factorials
  have coll : ∀ a b : ℕ, a < b → 2 ≤ b → b ≤ p - 1 → (a ! : ZMod p) = (b ! : ZMod p) →
      a ≤ 1 ∧ b + 2 = p := by
    intro a b hab hb2 hb h
    by_cases ha : 2 ≤ a
    · have := inj (show a ∈ Set.Icc 2 (p - 1) from ⟨ha, by omega⟩)
        (show b ∈ Set.Icc 2 (p - 1) from ⟨hb2, hb⟩) h
      omega
    · have ha1 : a ! = 1 := by
        have : a = 0 ∨ a = 1 := by omega
        rcases this with rfl | rfl <;> rfl
      rw [ha1, Nat.cast_one, ← h1] at h
      have := inj (show b ∈ Set.Icc 2 (p - 1) from ⟨hb2, hb⟩)
        (show p - 2 ∈ Set.Icc 2 (p - 1) from ⟨by omega, by omega⟩) h.symm
      omega
  -- no root of `x (x + 1) = 1`
  have noquad : ∀ x : ZMod p, x * (x + 1) ≠ 1 := by
    intro x hx
    have hkx : ((x.val : ℕ) : ZMod p) = x := ZMod.natCast_zmod_val x
    have hlt : x.val < p := ZMod.val_lt x
    generalize x.val = k at hkx hlt
    rcases k with _ | j
    · rw [← hkx] at hx; simp at hx
    have hj : j + 2 ≠ p := by
      rintro rfl
      have : (((j + 1) + 1 : ℕ) : ZMod (j + 2)) = 0 := ZMod.natCast_self (j + 2)
      rw [Nat.cast_add, hkx] at this
      rw [Nat.cast_one] at this
      rw [this] at hx; simp at hx
    have hf : ((j ! : ℕ) : ZMod p) = ((j + 2)! : ℕ) := by
      rw [Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      push_cast at hkx
      subst hkx
      linear_combination (-(j ! : ZMod p)) * hx
    have := coll j (j + 2) (by omega) (by omega) (by omega) hf
    omega
  -- no root of `x (x + 1) (x + 2) = 1`
  have nocub : ∀ x : ZMod p, x * (x + 1) * (x + 2) ≠ 1 := by
    intro x hx
    have hkx : ((x.val : ℕ) : ZMod p) = x := ZMod.natCast_zmod_val x
    have hlt : x.val < p := ZMod.val_lt x
    generalize x.val = k at hkx hlt
    rcases k with _ | j
    · rw [← hkx] at hx; simp at hx
    have hj : j + 2 ≠ p := by
      rintro rfl
      have : (((j + 1) + 1 : ℕ) : ZMod (j + 2)) = 0 := ZMod.natCast_self (j + 2)
      rw [Nat.cast_add, hkx] at this
      rw [Nat.cast_one] at this
      rw [this] at hx; simp at hx
    have hj3 : j + 3 ≠ p := by
      rintro rfl
      have : (((j + 1) + 2 : ℕ) : ZMod (j + 3)) = 0 := ZMod.natCast_self (j + 3)
      rw [Nat.cast_add, hkx] at this
      rw [Nat.cast_ofNat] at this
      rw [mul_assoc, mul_comm (x + 1), ← mul_assoc] at hx
      rw [this] at hx; simp at hx
    have hf : ((j ! : ℕ) : ZMod p) = ((j + 3)! : ℕ) := by
      rw [Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      push_cast at hkx
      subst hkx
      linear_combination (-(j ! : ZMod p)) * hx
    have := coll j (j + 3) (by omega) (by omega) (by omega) hf
    have hp6 : p = 6 := by omega
    rw [hp6] at hp
    exact absurd hp (by norm_num)
  have h2ne : (2 : ZMod p) ≠ 0 := by
    have := natCast_ne_zero_of_lt (p := p) 2 (by omega) (by omega)
    simpa using this
  -- `5` is not a square
  have hfive : ¬ IsSquare (5 : ZMod p) := by
    rintro ⟨s, hs⟩
    apply noquad ((s - 1) / 2)
    have hx : 2 * ((s - 1) / 2) = s - 1 := mul_div_cancel₀ _ h2ne
    generalize (s - 1) / 2 = x at hx
    have h4 : (2 : ZMod p) * 2 * (x * (x + 1) - 1) = 0 := by
      linear_combination (2 * x + s + 1) * hx - hs
    rcases mul_eq_zero.1 h4 with h | h
    · exact absurd h (mul_ne_zero h2ne h2ne)
    · exact sub_eq_zero.1 h
  -- `-23` is a square
  have h23 : IsSquare (-23 : ZMod p) := by
    apply isSquare_neg23_of_no_root p
    intro z hz
    apply nocub (z - 1)
    linear_combination hz
  -- parity bookkeeping
  obtain ⟨m, hm⟩ : ∃ m, p = 2 * m + 1 := ⟨p / 2, by have := hp.eq_two_or_odd; omega⟩
  have hm2 : (p - 1) / 2 = m := by omega
  rw [hm2]
  -- `k! (p-1-k)! = (-1)^(k+1)`
  have A : ∀ k, k ≤ p - 1 → (k ! : ZMod p) * ((p - 1 - k)! : ZMod p) = (-1) ^ (k + 1) := by
    intro k
    induction k with
    | zero => intro _; simp [W]
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      obtain ⟨n, hn⟩ : ∃ n, p - 1 - k = n + 1 := ⟨p - 1 - (k + 1), by omega⟩
      have hn' : p - 1 - (k + 1) = n := by omega
      rw [hn, Nat.factorial_succ] at ih'
      rw [hn', Nat.factorial_succ]
      have hc : (n : ZMod p) + 1 + (k + 1) = 0 := by
        have : ((n + 1 + (k + 1) : ℕ) : ZMod p) = 0 := by
          rw [show n + 1 + (k + 1) = p by omega]; exact ZMod.natCast_self p
        push_cast at this; exact this
      push_cast at ih' ⊢
      linear_combination (-1) * ih' + (k ! : ZMod p) * (n ! : ZMod p) * hc
  set u : ZMod p := (m ! : ZMod p) with hu
  have hu2 : u * u = (-1) ^ (m + 1) := by
    have := A m (by omega)
    rwa [show p - 1 - m = m by omega] at this
  have hune : u ≠ 0 := by
    intro h0
    rw [h0] at hu2
    have : ((-1 : ZMod p) ^ (m + 1)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
    rw [← hu2] at this; simp at this
  have hQ : ∏ k ∈ range p, (k ! : ZMod p) = u * ∏ k ∈ range m, (-1 : ZMod p) ^ (k + 1) := by
    have hr : range p = range (m + (m + 1)) := congrArg range (by omega)
    rw [hr]
    apply prod_fold (ZMod p) (fun k => (k ! : ZMod p)) m
    intro k hk
    have := A k (by omega)
    rwa [show p - 1 - k = 2 * m - k by omega] at this
  -- the image of the factorials and the missing residue
  have injF : Set.InjOn (fun k : ℕ => (k ! : ZMod p)) (Finset.Icc 2 (p - 1) : Finset ℕ) := by
    rw [Finset.coe_Icc]; exact inj
  set F : Finset (ZMod p) := (Finset.Icc 2 (p - 1)).image (fun k : ℕ => (k ! : ZMod p)) with hF
  have hFcard : F.card = p - 2 := by
    rw [hF, Finset.card_image_of_injOn injF, Nat.card_Icc]; omega
  have hF0 : F ⊆ univ.erase 0 := by
    intro x hx
    rw [hF, mem_image] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    rw [mem_Icc] at hk
    rw [mem_erase]
    refine ⟨?_, mem_univ _⟩
    intro h0
    rw [ZMod.natCast_eq_zero_iff, hp.dvd_factorial] at h0
    omega
  have hEcard : (univ.erase (0 : ZMod p)).card = p - 1 := by
    rw [card_erase_of_mem (mem_univ _), Finset.card_univ, ZMod.card]
  have hGcard : ((univ.erase (0 : ZMod p)) \ F).card = 1 := by
    have := card_sdiff_add_card_eq_card hF0
    omega
  obtain ⟨r, hr⟩ := card_eq_one.1 hGcard
  have hW : ∏ x ∈ univ.erase (0 : ZMod p), x = -1 := by
    have himg : univ.erase (0 : ZMod p) = (Ico 1 p).image (fun k : ℕ => (k : ZMod p)) := by
      ext x
      simp only [mem_image, mem_Ico, mem_erase, mem_univ, and_true]
      constructor
      · intro hx
        refine ⟨x.val, ⟨?_, ZMod.val_lt x⟩, ZMod.natCast_zmod_val x⟩
        rcases Nat.eq_zero_or_pos x.val with h | h
        · exact absurd ((ZMod.val_eq_zero x).1 h) hx
        · exact h
      · rintro ⟨k, ⟨hk1, hk2⟩, rfl⟩
        exact natCast_ne_zero_of_lt k (by omega) hk2
    rw [himg, prod_image, ZMod.prod_Ico_one_prime]
    intro a ha b hb hab
    simp only [coe_Ico, Set.mem_Ico] at ha hb
    have := (ZMod.natCast_eq_natCast_iff' a b p).1 hab
    rwa [Nat.mod_eq_of_lt ha.2, Nat.mod_eq_of_lt hb.2] at this
  have hFprod : ∏ x ∈ F, x = ∏ k ∈ range p, (k ! : ZMod p) := by
    rw [hF, prod_image injF, ← prod_range_mul_prod_Ico _ (show 2 ≤ p by omega)]
    have : Finset.Icc 2 (p - 1) = Ico 2 p := by
      ext k; simp only [mem_Icc, mem_Ico]; omega
    rw [this]
    simp [prod_range_succ]
  have hR : r * (u * ∏ k ∈ range m, (-1 : ZMod p) ^ (k + 1)) = -1 := by
    rw [← hQ, ← hFprod, ← hW, ← prod_sdiff hF0, hr, prod_singleton]
  have hrF : r ∉ F := by
    have : r ∈ (univ.erase (0 : ZMod p)) \ F := by rw [hr]; exact mem_singleton_self r
    exact (mem_sdiff.1 this).2
  have huF : u ∈ F := by
    rw [hF, mem_image]
    exact ⟨m, by rw [mem_Icc]; omega, rfl⟩
  -- parity of `m`
  obtain ⟨t, ht | ht⟩ := Nat.even_or_odd' m
  swap
  · exfalso
    have hone : (-1 : ZMod p) ^ (m + 1) = 1 := Even.neg_one_pow ⟨t + 1, by omega⟩
    rw [hone] at hu2
    have : (u - 1) * (u + 1) = 0 := by linear_combination hu2
    rcases mul_eq_zero.1 this with h | h
    · have hu1 : (m ! : ZMod p) = ((p - 2)! : ZMod p) := by rw [h1, ← hu]; exact sub_eq_zero.1 h
      have := inj (show m ∈ Set.Icc 2 (p - 1) from ⟨by omega, by omega⟩)
        (show p - 2 ∈ Set.Icc 2 (p - 1) from ⟨by omega, by omega⟩) hu1
      omega
    · have hu1 : (m ! : ZMod p) = ((p - 1)! : ZMod p) := by
        rw [W, ← hu]; exact eq_neg_of_add_eq_zero_left h
      have := inj (show m ∈ Set.Icc 2 (p - 1) from ⟨by omega, by omega⟩)
        (show p - 1 ∈ Set.Icc 2 (p - 1) from ⟨by omega, by omega⟩) hu1
      omega
  have hneg : (-1 : ZMod p) ^ (m + 1) = -1 := Odd.neg_one_pow ⟨t, by omega⟩
  rw [hneg] at hu2
  rw [ht, sign_prod] at hR
  have htodd : t % 2 = 1 := by
    by_contra hte
    have hev : (-1 : ZMod p) ^ t = 1 := Even.neg_one_pow ⟨t / 2, by omega⟩
    rw [hev] at hR
    have : u * (r - u) = 0 := by linear_combination hR - hu2
    rcases mul_eq_zero.1 this with h | h
    · exact hune h
    · exact hrF (by rw [sub_eq_zero.1 h]; exact huF)
  have hodd : (-1 : ZMod p) ^ t = -1 := Odd.neg_one_pow ⟨t / 2, by omega⟩
  rw [hodd] at hR
  have hru : r = -u := by
    have : u * (r + u) = 0 := by linear_combination -hR + hu2
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hune
    · exact eq_neg_of_add_eq_zero_left h
  refine ⟨by omega, hfive, h23, ?_⟩
  intro x hx0
  rw [← hru]
  constructor
  · intro hx
    have hxF : x ∉ F := by
      rw [hF, mem_image]
      rintro ⟨k, hk, hkx⟩
      exact hx k hk hkx
    have : x ∈ (univ.erase (0 : ZMod p)) \ F := mem_sdiff.2 ⟨mem_erase.2 ⟨hx0, mem_univ _⟩, hxF⟩
    rw [hr] at this
    exact mem_singleton.1 this
  · rintro rfl k hk hkx
    apply hrF
    rw [hF, mem_image]
    exact ⟨k, hk, hkx⟩

end Erdos478RS
