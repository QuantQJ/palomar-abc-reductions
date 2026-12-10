/-
Copyright 2026 James Campbell Ross Stuart Kerr.
Licensed under the Apache License, Version 2.0 (see LICENSE).
The definitions of the namespace `AbcInequalityRationals` are by Levent Alpöge (see NOTICE).
-/
module

public import Mathlib

/-!
# Solution: two reductions of the abc inequality

* `WildForm.statement_iff_wild`: `AbcInequalityRationals.Statement` is equivalent to a bound for
  the wild index `c / rad c` of `c = a + b`, with the same constants.
* `WildForm.wildIndex_dvd_det`: the wild index divides the determinant of every nonsingular matrix
  of multiplicative relations modulo `c`.
* `Descent.abc_of_descent_alone`, `Descent.abc_sqrt_of_descent_alone`: the hypothesis
  `Descent.DescentAt e` implies the abc inequality at every exponent `1 + 1/(n+1)` and a
  square-root bound for `log c - log rad(abc)`.
* `Descent.weak_descent_induction`: the abstract induction, with the radical dropping by a
  fraction `θ` of the excess.

`AbcInequalityRationals.Statement` and `Descent.DescentAt e` are not proved here.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace AbcInequalityRationals

section

namespace AbcStatement

open NumberField Height IsDedekindDomain Real Module

def naturalRadical (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p

def NaturalInequalityAt (ε K : ℝ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → (c : ℝ) ≤ K * (naturalRadical (a * b * c) : ℝ) ^ (1 + ε)

end AbcStatement

end

section

namespace AbcStatement

def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ tower h x

end AbcStatement

end

section

namespace AbcStatement

def AbcInequality : Prop := ∀ n : ℕ, NaturalInequalityAt (1 / (n + 1)) (tower 3 (12 * n + 90) : ℕ)

end AbcStatement

end

def Statement : Prop :=
  AbcStatement.AbcInequality


end AbcInequalityRationals

/-! # The wild form

`wildIndex c = c / rad c` is the size of the wild part of the unit group modulo `c`
(the `p`-power layers, cut out by the `p`-adic logarithm congruences).
`WildFormAt` bounds it by the radicals; `statement_iff_wild` shows this is exactly
`AbcInequalityRationals.Statement`, with the same constants. -/

namespace WildForm

open AbcInequalityRationals.AbcStatement (naturalRadical NaturalInequalityAt tower)

/-- `∏ p ∣ c, p ^ (v_p(c) - 1)`: the index of the wild lattice. -/
def wildIndex (c : ℕ) : ℕ := ∏ p ∈ c.primeFactors, p ^ (c.factorization p - 1)

theorem naturalRadical_pos (m : ℕ) : 0 < naturalRadical m :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

theorem rad_mul_wildIndex {c : ℕ} (hc : c ≠ 0) : naturalRadical c * wildIndex c = c := by
  unfold naturalRadical wildIndex
  rw [← Finset.prod_mul_distrib]
  have h : ∀ p ∈ c.primeFactors, p * p ^ (c.factorization p - 1) = p ^ c.factorization p := by
    intro p hp
    have h1 : 1 ≤ c.factorization p :=
      (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hc (Nat.dvd_of_mem_primeFactors hp)
    rw [← pow_succ']
    congr 1
    omega
  rw [Finset.prod_congr rfl h]
  exact (Nat.prod_primeFactors_pow_factorization hc).symm

/-- The link to the relation lattice: whatever `rad c * D` is divisible by `c`, `D` is divisible
by the wild index.  With `dvd_rad_mul_det` this says the wild index divides the determinant of
every relation matrix. -/
theorem wildIndex_dvd_of_dvd_rad_mul {c D : ℕ} (hc : c ≠ 0) (h : c ∣ naturalRadical c * D) :
    wildIndex c ∣ D := by
  have h' : naturalRadical c * wildIndex c ∣ naturalRadical c * D := by rwa [rad_mul_wildIndex hc]
  exact (Nat.mul_dvd_mul_iff_left (naturalRadical_pos c)).mp h'

theorem naturalRadical_mul_of_coprime {m n : ℕ} (h : m.Coprime n) :
    naturalRadical (m * n) = naturalRadical m * naturalRadical n := by
  unfold naturalRadical
  rw [h.primeFactors_mul, Finset.prod_union h.disjoint_primeFactors]

/-- The wild form at `(ε, K)`: `c / rad c ≤ K · rad(ab)^(1+ε) · rad(c)^ε` for `c = a + b`. -/
def WildFormAt (ε K : ℝ) : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b →
    (wildIndex (a + b) : ℝ) ≤
      K * (naturalRadical (a * b) : ℝ) ^ (1 + ε) * (naturalRadical (a + b) : ℝ) ^ ε

theorem wildFormAt_iff (ε K : ℝ) : WildFormAt ε K ↔ NaturalInequalityAt ε K := by
  have key : ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b →
      ((wildIndex (a + b) : ℝ) ≤
          K * (naturalRadical (a * b) : ℝ) ^ (1 + ε) * (naturalRadical (a + b) : ℝ) ^ ε ↔
        ((a + b : ℕ) : ℝ) ≤ K * (naturalRadical (a * b * (a + b)) : ℝ) ^ (1 + ε)) := by
    intro a b ha hb hab
    have hc : a + b ≠ 0 := by omega
    have hcop : (a * b).Coprime (a + b) :=
      Nat.Coprime.mul_left (Nat.coprime_self_add_right.mpr hab) (Nat.coprime_add_self_right.mpr hab.symm)
    have hR2 : (0 : ℝ) < naturalRadical (a + b) := by exact_mod_cast naturalRadical_pos (a + b)
    have hR1 : (0 : ℝ) ≤ naturalRadical (a * b) := by positivity
    have hsplit : ((a + b : ℕ) : ℝ) = naturalRadical (a + b) * wildIndex (a + b) := by
      exact_mod_cast (rad_mul_wildIndex hc).symm
    rw [hsplit, naturalRadical_mul_of_coprime hcop, Nat.cast_mul, Real.mul_rpow hR1 hR2.le,
      Real.rpow_add hR2, Real.rpow_one]
    constructor
    · intro h
      calc (naturalRadical (a + b) : ℝ) * wildIndex (a + b)
          ≤ naturalRadical (a + b) * (K * (naturalRadical (a * b) : ℝ) ^ (1 + ε) *
              (naturalRadical (a + b) : ℝ) ^ ε) := mul_le_mul_of_nonneg_left h hR2.le
        _ = _ := by ring
    · intro h
      have h2 : (naturalRadical (a + b) : ℝ) * wildIndex (a + b) ≤
          naturalRadical (a + b) * (K * (naturalRadical (a * b) : ℝ) ^ (1 + ε) *
              (naturalRadical (a + b) : ℝ) ^ ε) := by
        calc _ ≤ _ := h
          _ = _ := by ring
      exact le_of_mul_le_mul_left h2 hR2
  constructor
  · intro h a b c ha hb hab hsum
    subst hsum
    exact (key a b ha hb hab).mp (h a b ha hb hab)
  · intro h a b ha hb hab
    exact (key a b ha hb hab).mpr (h a b (a + b) ha hb hab rfl)

/-- The wild form with Alpöge's constants. -/
def WildStatement : Prop := ∀ n : ℕ, WildFormAt (1 / (n + 1)) (tower 3 (12 * n + 90) : ℕ)

theorem statement_iff_wild : AbcInequalityRationals.Statement ↔ WildStatement :=
  forall_congr' fun _ => (wildFormAt_iff _ _).symm

theorem statement_of_wild (h : WildStatement) : AbcInequalityRationals.Statement :=
  statement_iff_wild.mpr h

end WildForm


open Matrix

namespace AbcLattice

theorem zpow_finset_sum {G ι : Type*} [CommGroup G] (a : G) (s : Finset ι) (f : ι → ℤ) :
    a ^ (∑ i ∈ s, f i) = ∏ i ∈ s, a ^ f i := by
  classical
  refine Finset.induction_on s (by simp) ?_
  intro x s hx ih
  rw [Finset.sum_insert hx, Finset.prod_insert hx, _root_.zpow_add, ih]

/-- If every row of `A * M` is built from rows of `M`, relations for `M` give relations for `A * M`. -/
theorem relations_mul {G n : Type*} [CommGroup G] [Fintype n] [DecidableEq n]
    (g : n → G) (M A : Matrix n n ℤ) (h : ∀ i, ∏ j, g j ^ M i j = 1) (i : n) :
    ∏ k, g k ^ (A * M) i k = 1 := by
  have h1 : ∀ k, g k ^ (A * M) i k = ∏ l, (g k ^ M l k) ^ A i l := by
    intro k
    rw [Matrix.mul_apply, zpow_finset_sum]
    refine Finset.prod_congr rfl ?_
    intro l _
    rw [_root_.zpow_mul']
  calc ∏ k, g k ^ (A * M) i k
      = ∏ k, ∏ l, (g k ^ M l k) ^ A i l := Finset.prod_congr rfl (fun k _ => h1 k)
    _ = ∏ l, ∏ k, (g k ^ M l k) ^ A i l := Finset.prod_comm
    _ = ∏ l, (∏ k, g k ^ M l k) ^ A i l := by
        refine Finset.prod_congr rfl ?_
        intro l _
        rw [Finset.prod_zpow]
    _ = 1 := by simp [h]

/-- **Determinant theorem.** If `t` elements of a commutative group satisfy `t` multiplicative
relations with integer exponent matrix `M`, then each element raised to `det M` is `1`. -/
theorem zpow_det_eq_one {G n : Type*} [CommGroup G] [Fintype n] [DecidableEq n]
    (g : n → G) (M : Matrix n n ℤ) (h : ∀ i, ∏ j, g j ^ M i j = 1) (j : n) :
    g j ^ M.det = 1 := by
  have h2 := relations_mul g M (adjugate M) h j
  rw [Matrix.adjugate_mul] at h2
  have h3 : ∏ k, g k ^ (M.det • (1 : Matrix n n ℤ)) j k = g j ^ M.det := by
    rw [Finset.prod_eq_single j]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  rw [h3] at h2
  exact h2

/-- The order of each element divides the determinant. -/
theorem orderOf_dvd_det {G n : Type*} [CommGroup G] [Fintype n] [DecidableEq n]
    (g : n → G) (M : Matrix n n ℤ) (h : ∀ i, ∏ j, g j ^ M i j = 1) (j : n) :
    (orderOf (g j) : ℤ) ∣ M.det :=
  orderOf_dvd_iff_zpow_eq_one.mpr (zpow_det_eq_one g M h j)

end AbcLattice


namespace AbcLattice

/-- Codex's baseline, rebuilt: for an odd prime `p` dividing `g^m + 1`,
`v_p(g^m + 1) = v_p(g^(p-1) - 1) + v_p(m)`. -/
theorem fermat_baseline (p g m : ℕ) [hp : Fact p.Prime] (hodd : Odd p) (hg : 2 ≤ g) (hm : m ≠ 0)
    (hdvd : p ∣ g ^ m + 1) :
    padicValNat p (g ^ m + 1) = padicValNat p (g ^ (p - 1) - 1) + padicValNat p m := by
  have hp' := hp.out
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact absurd hodd (by decide)
  have hp3 : 3 ≤ p := by
    have := hp'.two_le
    omega
  have hpg : ¬ p ∣ g := by
    intro h
    have h1 : p ∣ g ^ m := dvd_pow h hm
    have h2 : p ∣ 1 := (Nat.dvd_add_right h1).mp hdvd
    exact hp'.one_lt.ne' (Nat.dvd_one.mp h2)
  have hX1 : 1 < g ^ m := Nat.one_lt_pow hm (by omega)
  obtain ⟨k, hk⟩ : ∃ k, g ^ m = k + 1 := ⟨g ^ m - 1, by omega⟩
  have hXm : ¬ p ∣ g ^ m - 1 := by
    intro h
    have h2 : p ∣ (g ^ m + 1) - (g ^ m - 1) := Nat.dvd_sub hdvd h
    have h3 : (g ^ m + 1) - (g ^ m - 1) = 2 := by omega
    rw [h3] at h2
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp' Nat.prime_two).mp h2)
  have hfac : g ^ (2 * m) - 1 = (g ^ m - 1) * (g ^ m + 1) := by
    have h1 : g ^ (2 * m) = g ^ m * g ^ m := by rw [two_mul, pow_add]
    rw [h1, hk]
    apply Nat.sub_eq_of_eq_add
    simp only [Nat.add_sub_cancel]
    ring
  have hne1 : g ^ m - 1 ≠ 0 := by omega
  have hne2 : g ^ m + 1 ≠ 0 := by omega
  have v1 : padicValNat p (g ^ (2 * m) - 1) = padicValNat p (g ^ m + 1) := by
    rw [hfac, padicValNat.mul hne1 hne2, padicValNat.eq_zero_of_not_dvd hXm, zero_add]
  have hY1 : 1 < g ^ (2 * m) := Nat.one_lt_pow (by omega) (by omega)
  have hYd : p ∣ g ^ (2 * m) - 1 := by
    rw [hfac]
    exact Dvd.dvd.mul_left hdvd _
  have hYn : ¬ p ∣ g ^ (2 * m) := fun h => hpg (hp'.dvd_of_dvd_pow h)
  have way1 := padicValNat.pow_sub_pow hodd hY1 hYd hYn (n := p - 1) (by omega)
  rw [one_pow] at way1
  have hpm1 : padicValNat p (p - 1) = 0 :=
    padicValNat.eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  rw [hpm1, add_zero, v1] at way1
  -- second way: base g^(p-1), exponent 2m
  have hcop : Nat.Coprime g p := ((Nat.Prime.coprime_iff_not_dvd hp').mpr hpg).symm
  have hfer : g ^ (p - 1) ≡ 1 [MOD p] := by
    have := Nat.ModEq.pow_totient hcop
    rwa [Nat.totient_prime hp'] at this
  have hZ1 : 1 < g ^ (p - 1) := Nat.one_lt_pow (by omega) (by omega)
  have hZd : p ∣ g ^ (p - 1) - 1 := (Nat.modEq_iff_dvd' (by omega)).mp hfer.symm
  have hZn : ¬ p ∣ g ^ (p - 1) := fun h => hpg (hp'.dvd_of_dvd_pow h)
  have way2 := padicValNat.pow_sub_pow hodd hZ1 hZd hZn (n := 2 * m) (by omega)
  rw [one_pow] at way2
  have h2m : padicValNat p (2 * m) = padicValNat p m := by
    rw [padicValNat.mul (by norm_num) hm]
    have : padicValNat p 2 = 0 := by
      apply padicValNat.eq_zero_of_not_dvd
      intro h
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp' Nat.prime_two).mp h)
    rw [this, zero_add]
  rw [h2m] at way2
  have hsame : (g ^ (2 * m)) ^ (p - 1) = (g ^ (p - 1)) ^ (2 * m) := by
    rw [← pow_mul, ← pow_mul, mul_comm]
  rw [hsame] at way1
  rw [← way1, way2]

/-- A repeated odd prime of `g^m + 1` not dividing `m` is a Wieferich prime to base `g`. -/
theorem wieferich_of_sq_dvd (p g m : ℕ) [hp : Fact p.Prime] (hodd : Odd p) (hg : 2 ≤ g) (hm : m ≠ 0)
    (hsq : p ^ 2 ∣ g ^ m + 1) (hpm : ¬ p ∣ m) : p ^ 2 ∣ g ^ (p - 1) - 1 := by
  have hdvd : p ∣ g ^ m + 1 := Dvd.dvd.trans (dvd_pow_self p (by norm_num)) hsq
  have hb := fermat_baseline p g m hodd hg hm hdvd
  rw [padicValNat.eq_zero_of_not_dvd hpm, add_zero] at hb
  have h2 : 2 ≤ padicValNat p (g ^ m + 1) :=
    (padicValNat_dvd_iff_le (by positivity)).mp hsq
  have hne : g ^ (p - 1) - 1 ≠ 0 := by
    have : 1 < g ^ (p - 1) := Nat.one_lt_pow (by have := hp.out.two_le; omega) (by omega)
    omega
  exact (padicValNat_dvd_iff_le hne).mpr (hb ▸ h2)

end AbcLattice


namespace AbcLattice

/-- General lifting step: for an odd prime `p` not dividing `x`, if `p ∣ x^N - 1` then
`v_p(x^N - 1) = v_p(x^(p-1) - 1) + v_p(N)`. -/
theorem pow_sub_one_val (p x N : ℕ) [hp : Fact p.Prime] (hodd : Odd p) (hx : 2 ≤ x) (hN : N ≠ 0)
    (hpx : ¬ p ∣ x) (hd : p ∣ x ^ N - 1) :
    padicValNat p (x ^ N - 1) = padicValNat p (x ^ (p - 1) - 1) + padicValNat p N := by
  have hp' := hp.out
  have hp3 : 3 ≤ p := by
    have := hp'.two_le
    rcases hodd with ⟨r, hr⟩
    omega
  have hY1 : 1 < x ^ N := Nat.one_lt_pow hN (by omega)
  have hYn : ¬ p ∣ x ^ N := fun h => hpx (hp'.dvd_of_dvd_pow h)
  have way1 := padicValNat.pow_sub_pow hodd hY1 hd hYn (n := p - 1) (by omega)
  rw [one_pow] at way1
  have hpm1 : padicValNat p (p - 1) = 0 :=
    padicValNat.eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  rw [hpm1, add_zero] at way1
  have hcop : Nat.Coprime x p := ((Nat.Prime.coprime_iff_not_dvd hp').mpr hpx).symm
  have hfer : x ^ (p - 1) ≡ 1 [MOD p] := by
    have := Nat.ModEq.pow_totient hcop
    rwa [Nat.totient_prime hp'] at this
  have hZ1 : 1 < x ^ (p - 1) := Nat.one_lt_pow (by omega) (by omega)
  have hZd : p ∣ x ^ (p - 1) - 1 := (Nat.modEq_iff_dvd' (by omega)).mp hfer.symm
  have hZn : ¬ p ∣ x ^ (p - 1) := fun h => hpx (hp'.dvd_of_dvd_pow h)
  have way2 := padicValNat.pow_sub_pow hodd hZ1 hZd hZn (n := N) hN
  rw [one_pow] at way2
  have hsame : (x ^ N) ^ (p - 1) = (x ^ (p - 1)) ^ N := by
    rw [← pow_mul, ← pow_mul, mul_comm]
  rw [hsame] at way1
  rw [← way1, way2]

/-- If `x^D ≡ 1` modulo `c`, then every odd prime `p` of `c` not dividing `x` satisfies
`v_p(c) ≤ v_p(x^(p-1) - 1) + v_p(D)`. -/
theorem val_le_of_pow_modEq_one (c p x D : ℕ) [hp : Fact p.Prime] (hodd : Odd p) (_hc0 : c ≠ 0)
    (hx : 2 ≤ x) (hD : D ≠ 0) (hpx : ¬ p ∣ x) (hpc : p ∣ c) (h : x ^ D ≡ 1 [MOD c]) :
    padicValNat p c ≤ padicValNat p (x ^ (p - 1) - 1) + padicValNat p D := by
  have hY1 : 1 < x ^ D := Nat.one_lt_pow hD (by omega)
  have hcd : c ∣ x ^ D - 1 := (Nat.modEq_iff_dvd' (by omega)).mp h.symm
  have hne : x ^ D - 1 ≠ 0 := by omega
  have hd : p ∣ x ^ D - 1 := hpc.trans hcd
  rw [← pow_sub_one_val p x D hodd hx hD hpx hd]
  have h1 : p ^ padicValNat p c ∣ x ^ D - 1 := pow_padicValNat_dvd.trans hcd
  exact (padicValNat_dvd_iff_le hne).mp h1

open Matrix in
/-- **Lattice bound.** Let `x₁,…,x_t ≥ 2` be coprime to `c`, and suppose they satisfy `t`
multiplicative relations modulo `c` with integer exponent matrix `M`, `det M ≠ 0`.
Then for every odd prime `p ∣ c` and every `j`:
`v_p(c) ≤ v_p(x_j^(p-1) - 1) + v_p(det M)`. -/
theorem val_le_det {t : ℕ} (c : ℕ) (hc0 : c ≠ 0) (x : Fin t → ℕ) (hx : ∀ j, 2 ≤ x j)
    (hc : ∀ j, (x j).Coprime c) (M : Matrix (Fin t) (Fin t) ℤ) (hdet : M.det ≠ 0)
    (hrel : ∀ i, ∏ j, (ZMod.unitOfCoprime (x j) (hc j)) ^ M i j = 1)
    (p : ℕ) [hp : Fact p.Prime] (hodd : Odd p) (hpc : p ∣ c) (j : Fin t) :
    padicValNat p c ≤ padicValNat p ((x j) ^ (p - 1) - 1) + padicValNat p M.det.natAbs := by
  have hu : (ZMod.unitOfCoprime (x j) (hc j)) ^ M.det = 1 :=
    zpow_det_eq_one (fun j => ZMod.unitOfCoprime (x j) (hc j)) M hrel j
  have hn : (ZMod.unitOfCoprime (x j) (hc j)) ^ M.det.natAbs = 1 := by
    rcases Int.natAbs_eq M.det with h | h
    · rw [h, zpow_natCast] at hu
      exact hu
    · rw [h, _root_.zpow_neg, inv_eq_one, zpow_natCast] at hu
      exact hu
  have hz : ((x j : ℕ) : ZMod c) ^ M.det.natAbs = 1 := by
    have := congrArg Units.val hn
    simpa [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime] using this
  have hmod : (x j) ^ M.det.natAbs ≡ 1 [MOD c] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    push_cast
    exact hz
  have hpx : ¬ p ∣ x j := by
    intro h
    have h1 : p ∣ Nat.gcd (x j) c := Nat.dvd_gcd h hpc
    rw [(hc j)] at h1
    exact hp.out.one_lt.ne' (Nat.dvd_one.mp h1)
  exact val_le_of_pow_modEq_one c p (x j) M.det.natAbs hodd hc0 (hx j)
    (Int.natAbs_ne_zero.mpr hdet) hpx hpc hmod

open Matrix in
/-- **Lattice bound, relations up to sign.** Same as `val_le_det`, but each relation is only
required to hold up to an element of square `1` (for instance `±1`). -/
theorem val_le_det_sign {t : ℕ} (c : ℕ) (hc0 : c ≠ 0) (x : Fin t → ℕ) (hx : ∀ j, 2 ≤ x j)
    (hc : ∀ j, (x j).Coprime c) (M : Matrix (Fin t) (Fin t) ℤ) (hdet : M.det ≠ 0)
    (hrel : ∀ i, (∏ j, (ZMod.unitOfCoprime (x j) (hc j)) ^ M i j) ^ 2 = 1)
    (p : ℕ) [hp : Fact p.Prime] (hodd : Odd p) (hpc : p ∣ c) (j : Fin t) :
    padicValNat p c ≤ padicValNat p ((x j) ^ (p - 1) - 1) + padicValNat p M.det.natAbs := by
  have hp' := hp.out
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact absurd hodd (by decide)
  have hsq : ∀ i, ∏ k, ((ZMod.unitOfCoprime (x k) (hc k)) ^ 2) ^ M i k = 1 := by
    intro i
    rw [← hrel i, ← Finset.prod_pow]
    refine Finset.prod_congr rfl ?_
    intro k _
    rw [← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul, mul_comm]
  have hu : ((ZMod.unitOfCoprime (x j) (hc j)) ^ 2) ^ M.det = 1 :=
    zpow_det_eq_one (fun k => (ZMod.unitOfCoprime (x k) (hc k)) ^ 2) M hsq j
  have hn : ((ZMod.unitOfCoprime (x j) (hc j)) ^ 2) ^ M.det.natAbs = 1 := by
    rcases Int.natAbs_eq M.det with h | h
    · rw [h, zpow_natCast] at hu
      exact hu
    · rw [h, _root_.zpow_neg, inv_eq_one, zpow_natCast] at hu
      exact hu
  rw [← pow_mul] at hn
  have hz : ((x j : ℕ) : ZMod c) ^ (2 * M.det.natAbs) = 1 := by
    have := congrArg Units.val hn
    simpa [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime] using this
  have hmod : (x j) ^ (2 * M.det.natAbs) ≡ 1 [MOD c] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    push_cast
    exact hz
  have hpx : ¬ p ∣ x j := by
    intro h
    have h1 : p ∣ Nat.gcd (x j) c := Nat.dvd_gcd h hpc
    rw [(hc j)] at h1
    exact hp'.one_lt.ne' (Nat.dvd_one.mp h1)
  have hD : M.det.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hdet
  have h := val_le_of_pow_modEq_one c p (x j) (2 * M.det.natAbs) hodd hc0 (hx j)
    (by omega) hpx hpc hmod
  have h2 : padicValNat p (2 * M.det.natAbs) = padicValNat p M.det.natAbs := by
    rw [padicValNat.mul (by norm_num) hD]
    have : padicValNat p 2 = 0 := by
      apply padicValNat.eq_zero_of_not_dvd
      intro h
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp' Nat.prime_two).mp h)
    rw [this, zero_add]
  rwa [h2] at h

open Matrix in
/-- **Global form.** Let `c` be odd. Suppose `x₁,…,x_t` (each `≥ 2`, coprime to `c`) satisfy `t`
relations modulo `c` up to sign with exponent matrix `M`, `det M ≠ 0`, and that every prime `p`
of `c` has some `x_j` that is not Wieferich at `p`. Then `c ∣ rad(c) * |det M|`. -/
theorem dvd_rad_mul_det {t : ℕ} (c : ℕ) (hc0 : c ≠ 0) (hcodd : Odd c) (x : Fin t → ℕ)
    (hx : ∀ j, 2 ≤ x j) (hc : ∀ j, (x j).Coprime c) (M : Matrix (Fin t) (Fin t) ℤ)
    (hdet : M.det ≠ 0)
    (hrel : ∀ i, (∏ j, (ZMod.unitOfCoprime (x j) (hc j)) ^ M i j) ^ 2 = 1)
    (hnw : ∀ p : ℕ, p.Prime → p ∣ c → ∃ j, padicValNat p ((x j) ^ (p - 1) - 1) = 1) :
    c ∣ (∏ p ∈ c.primeFactors, p) * M.det.natAbs := by
  have hrad0 : (∏ p ∈ c.primeFactors, p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero)
  have hD : M.det.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hdet
  rw [← Nat.factorization_prime_le_iff_dvd hc0 (mul_ne_zero hrad0 hD)]
  intro p hp
  haveI := Fact.mk hp
  by_cases hpc : p ∣ c
  · have hp2 : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr hcodd) (even_iff_two_dvd.mpr hpc)
    have hoddp : Odd p := hp.odd_of_ne_two hp2
    obtain ⟨j, hj⟩ := hnw p hp hpc
    have h := val_le_det_sign c hc0 x hx hc M hdet hrel p hoddp hpc j
    rw [hj] at h
    have h1 : 1 ≤ padicValNat p (∏ q ∈ c.primeFactors, q) :=
      one_le_padicValNat_of_dvd hrad0
        (Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp, hpc, hc0⟩))
    rw [Nat.factorization_mul hrad0 hD, Finsupp.add_apply, Nat.factorization_def _ hp,
      Nat.factorization_def _ hp, Nat.factorization_def _ hp]
    omega
  · rw [Nat.factorization_eq_zero_of_not_dvd hpc]
    exact Nat.zero_le _

/-- Size form of `dvd_rad_mul_det`: `c ≤ rad(c) * |det M|`. -/
theorem le_rad_mul_det {t : ℕ} (c : ℕ) (hc0 : c ≠ 0) (hcodd : Odd c) (x : Fin t → ℕ)
    (hx : ∀ j, 2 ≤ x j) (hc : ∀ j, (x j).Coprime c) (M : Matrix (Fin t) (Fin t) ℤ)
    (hdet : M.det ≠ 0)
    (hrel : ∀ i, (∏ j, (ZMod.unitOfCoprime (x j) (hc j)) ^ M i j) ^ 2 = 1)
    (hnw : ∀ p : ℕ, p.Prime → p ∣ c → ∃ j, padicValNat p ((x j) ^ (p - 1) - 1) = 1) :
    c ≤ (∏ p ∈ c.primeFactors, p) * M.det.natAbs := by
  have hrad0 : (∏ p ∈ c.primeFactors, p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero)
  have hD : M.det.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hdet
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero (mul_ne_zero hrad0 hD))
    (dvd_rad_mul_det c hc0 hcodd x hx hc M hdet hrel hnw)

open Matrix in
/-- **Unconditional global form.** No Wieferich hypothesis. For odd `c`, `t` relations modulo `c`
up to sign with `det M ≠ 0`, and any chosen index `j`:
`c ∣ rad(c) * (∏_{p ∣ c} p^(w_p - 1)) * |det M|`, where `w_p = v_p(x_j^(p-1) - 1)`. -/
theorem dvd_rad_mul_wieferich_mul_det {t : ℕ} (c : ℕ) (hc0 : c ≠ 0) (hcodd : Odd c)
    (x : Fin t → ℕ) (hx : ∀ j, 2 ≤ x j) (hc : ∀ j, (x j).Coprime c)
    (M : Matrix (Fin t) (Fin t) ℤ) (hdet : M.det ≠ 0)
    (hrel : ∀ i, (∏ j, (ZMod.unitOfCoprime (x j) (hc j)) ^ M i j) ^ 2 = 1) (j : Fin t) :
    c ∣ (∏ p ∈ c.primeFactors, p) *
        (∏ p ∈ c.primeFactors, p ^ (padicValNat p ((x j) ^ (p - 1) - 1) - 1)) *
        M.det.natAbs := by
  set R := ∏ p ∈ c.primeFactors, p with hR
  set W := ∏ p ∈ c.primeFactors, p ^ (padicValNat p ((x j) ^ (p - 1) - 1) - 1) with hW
  have hR0 : R ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero)
  have hW0 : W ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr
      (fun p hp => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)
  have hD : M.det.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hdet
  rw [← Nat.factorization_prime_le_iff_dvd hc0 (mul_ne_zero (mul_ne_zero hR0 hW0) hD)]
  intro p hp
  have := Fact.mk hp
  by_cases hpc : p ∣ c
  · have hp2 : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr hcodd) (even_iff_two_dvd.mpr hpc)
    have hoddp : Odd p := hp.odd_of_ne_two hp2
    have hmem : p ∈ c.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpc, hc0⟩
    have h := val_le_det_sign c hc0 x hx hc M hdet hrel p hoddp hpc j
    have h1 : 1 ≤ padicValNat p R :=
      one_le_padicValNat_of_dvd hR0 (Finset.dvd_prod_of_mem _ hmem)
    have h2 : padicValNat p ((x j) ^ (p - 1) - 1) - 1 ≤ padicValNat p W :=
      (padicValNat_dvd_iff_le hW0).mp
        (Finset.dvd_prod_of_mem (fun q => q ^ (padicValNat q ((x j) ^ (q - 1) - 1) - 1)) hmem)
    rw [Nat.factorization_mul (mul_ne_zero hR0 hW0) hD, Nat.factorization_mul hR0 hW0,
      Finsupp.add_apply, Finsupp.add_apply, Nat.factorization_def _ hp,
      Nat.factorization_def _ hp, Nat.factorization_def _ hp, Nat.factorization_def _ hp]
    omega
  · rw [Nat.factorization_eq_zero_of_not_dvd hpc]
    exact Nat.zero_le _

end AbcLattice

namespace WildForm

open AbcInequalityRationals.AbcStatement (naturalRadical)

/-- The wild index divides the determinant of every nonsingular relation matrix. -/
theorem wildIndex_dvd_det {t : ℕ} (c : ℕ) (hc0 : c ≠ 0) (hcodd : Odd c) (x : Fin t → ℕ)
    (hx : ∀ j, 2 ≤ x j) (hc : ∀ j, (x j).Coprime c) (M : Matrix (Fin t) (Fin t) ℤ)
    (hdet : M.det ≠ 0)
    (hrel : ∀ i, (∏ j, (ZMod.unitOfCoprime (x j) (hc j)) ^ M i j) ^ 2 = 1)
    (hnw : ∀ p : ℕ, p.Prime → p ∣ c → ∃ j, padicValNat p ((x j) ^ (p - 1) - 1) = 1) :
    wildIndex c ∣ M.det.natAbs :=
  wildIndex_dvd_of_dvd_rad_mul hc0 (AbcLattice.dvd_rad_mul_det c hc0 hcodd x hx hc M hdet hrel hnw)

end WildForm

/-! # Descent induction

If every triple has a companion whose radical is lower by the excess and whose excess is the
same (up to an additive error `e`), then the slope-two inequality implies slope `1 + 1/(n+1)`
for every `n`. -/

namespace Descent

open AbcInequalityRationals.AbcStatement (naturalRadical NaturalInequalityAt)

/-- Abstract form: `h` height, `r` log-radical, `D` the descent map. -/
theorem descent_induction {T : Type*} (h r : T → ℝ) (D : T → T) (e C : ℝ) (he : 0 ≤ e) (hC : 0 ≤ C)
    (hbase : ∀ t, h t - r t ≤ r t + C)
    (hrad : ∀ t, r (D t) ≤ 2 * r t - h t + e)
    (hht : ∀ t, r t - e ≤ h (D t)) :
    ∀ n : ℕ, ∀ t, h t - r t ≤ r t / ((n : ℝ) + 1) + (C + 3 * e * n) := by
  intro n
  induction n with
  | zero => intro t; simpa using hbase t
  | succ n ih =>
    intro t
    have hk : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hk1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) + 1 := by positivity
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have h1 := mul_le_mul_of_nonneg_left (ih (D t)) hk.le
    rw [mul_add, mul_div_cancel₀ _ hk.ne'] at h1
    have h2 := mul_le_mul_of_nonneg_left (hht t) hk.le
    have h3 := mul_le_mul_of_nonneg_left (hrad t) hk.le
    have h4 := hrad t
    have h5 : 0 ≤ ((n : ℝ) + 1) * e := mul_nonneg hk.le he
    have h6 : 0 ≤ (n : ℝ) * e := mul_nonneg hn he
    have key : (((n + 1 : ℕ) : ℝ) + 1) * (h t - r t) ≤
        r t + (((n + 1 : ℕ) : ℝ) + 1) * (C + 3 * e * ((n + 1 : ℕ) : ℝ)) := by
      push_cast
      nlinarith [mul_nonneg hn h6, mul_nonneg hn hC]
    have : h t - r t ≤ (r t + (((n + 1 : ℕ) : ℝ) + 1) * (C + 3 * e * ((n + 1 : ℕ) : ℝ))) /
        (((n + 1 : ℕ) : ℝ) + 1) := by
      rw [le_div_iff₀ hk1]; linarith
    calc h t - r t ≤ _ := this
      _ = r t / (((n + 1 : ℕ) : ℝ) + 1) + (C + 3 * e * ((n + 1 : ℕ) : ℝ)) := by
        field_simp

/-- The descent step for coprime triples, with additive error `e` on the logarithmic scale. -/
def DescentAt (e : ℝ) : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b → ∃ a' b' : ℕ, 0 < a' ∧ 0 < b' ∧ a'.Coprime b' ∧
    Real.log (naturalRadical (a' * b' * (a' + b'))) ≤
      2 * Real.log (naturalRadical (a * b * (a + b))) - Real.log ((a + b : ℕ) : ℝ) + e ∧
    Real.log (naturalRadical (a * b * (a + b))) - e ≤ Real.log ((a' + b' : ℕ) : ℝ)

/-- Slope two plus the descent step gives slope `1 + 1/(n+1)` for every `n`. -/
theorem abc_of_descent (e K₀ : ℝ) (he : 0 ≤ e) (hK : 1 ≤ K₀) (hbase : NaturalInequalityAt 1 K₀)
    (hd : DescentAt e) :
    ∀ n : ℕ, NaturalInequalityAt (1 / ((n : ℝ) + 1)) (K₀ * Real.exp (3 * e * n)) := by
  let T := {p : ℕ × ℕ // 0 < p.1 ∧ 0 < p.2 ∧ p.1.Coprime p.2}
  let h : T → ℝ := fun t => Real.log ((t.1.1 + t.1.2 : ℕ) : ℝ)
  let r : T → ℝ := fun t => Real.log (naturalRadical (t.1.1 * t.1.2 * (t.1.1 + t.1.2)))
  have hK0 : (0 : ℝ) < K₀ := by linarith
  have hRpos : ∀ m : ℕ, (0 : ℝ) < naturalRadical m := fun m => by
    exact_mod_cast WildForm.naturalRadical_pos m
  choose f hf using fun t : T => hd t.1.1 t.1.2 t.2.1 t.2.2.1 t.2.2.2
  choose g hg using hf
  let D : T → T := fun t => ⟨(f t, g t), (hg t).1, (hg t).2.1, (hg t).2.2.1⟩
  have hb : ∀ t, h t - r t ≤ r t + Real.log K₀ := by
    intro t
    have hc : (0 : ℝ) < ((t.1.1 + t.1.2 : ℕ) : ℝ) := by
      have := t.2.1; exact_mod_cast Nat.add_pos_left this _
    have h1 := hbase t.1.1 t.1.2 _ t.2.1 t.2.2.1 t.2.2.2 rfl
    have h2 := Real.log_le_log hc h1
    rw [Real.log_mul hK0.ne' (Real.rpow_pos_of_pos (hRpos _) _).ne', Real.log_rpow (hRpos _)] at h2
    show Real.log _ - Real.log _ ≤ Real.log _ + Real.log K₀
    linarith
  have main := descent_induction h r D e (Real.log K₀) he (Real.log_nonneg hK) hb
    (fun t => (hg t).2.2.2.1) (fun t => (hg t).2.2.2.2)
  intro n a b c ha hb' hab hsum
  subst hsum
  have hc : (0 : ℝ) < ((a + b : ℕ) : ℝ) := by exact_mod_cast Nat.add_pos_left ha _
  have h1 := main n ⟨(a, b), ha, hb', hab⟩
  have h1' : Real.log ((a + b : ℕ) : ℝ) - Real.log (naturalRadical (a * b * (a + b))) ≤
      Real.log (naturalRadical (a * b * (a + b))) / ((n : ℝ) + 1) + (Real.log K₀ + 3 * e * n) := h1
  have hR := hRpos (a * b * (a + b))
  rw [← Real.exp_log hc]
  have h2 : K₀ * Real.exp (3 * e * n) * (naturalRadical (a * b * (a + b)) : ℝ) ^ (1 + 1 / ((n : ℝ) + 1)) =
      Real.exp (Real.log K₀ + 3 * e * n +
        (1 + 1 / ((n : ℝ) + 1)) * Real.log (naturalRadical (a * b * (a + b)))) := by
    rw [Real.exp_add, Real.exp_add, Real.exp_log hK0, Real.rpow_def_of_pos hR, mul_comm (Real.log _)]
  rw [h2]
  apply Real.exp_le_exp.mpr
  have : (1 + 1 / ((n : ℝ) + 1)) * Real.log (naturalRadical (a * b * (a + b))) =
      Real.log (naturalRadical (a * b * (a + b))) +
        Real.log (naturalRadical (a * b * (a + b))) / ((n : ℝ) + 1) := by ring
  linarith

end Descent


namespace Descent

open AbcInequalityRationals.AbcStatement (naturalRadical NaturalInequalityAt)

/-- `rad (m n) ≤ rad m · n`. -/
theorem naturalRadical_mul_le (m n : ℕ) (hm : m ≠ 0) (hn : n ≠ 0) :
    naturalRadical (m * n) ≤ naturalRadical m * n := by
  unfold naturalRadical
  rw [Nat.primeFactors_mul hm hn]
  have h1 : ∏ p ∈ m.primeFactors ∪ n.primeFactors, p ≤
      (∏ p ∈ m.primeFactors, p) * ∏ p ∈ n.primeFactors, p := by
    rw [← Finset.prod_union_inter]
    exact Nat.le_mul_of_pos_right _ (Finset.prod_pos fun p hp =>
      (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).pos)
  exact h1.trans (Nat.mul_le_mul_left _ (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n)))

/-- Excess moves up: squaring a triple gives `a² + b(2a+b) = (a+b)²`, coprime, and the radical
grows by at most the factor `2a + b`. -/
theorem doubling (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) :
    0 < a ^ 2 ∧ 0 < b * (2 * a + b) ∧ (a ^ 2).Coprime (b * (2 * a + b)) ∧
      a ^ 2 + b * (2 * a + b) = (a + b) ^ 2 ∧
      naturalRadical (a ^ 2 * (b * (2 * a + b)) * (a + b) ^ 2) ≤
        naturalRadical (a * b * (a + b)) * (2 * a + b) := by
  refine ⟨by positivity, by positivity, ?_, by ring, ?_⟩
  · apply Nat.Coprime.pow_left
    apply Nat.Coprime.mul_right hab
    have : 2 * a + b = b + a * 2 := by ring
    rw [this, Nat.coprime_add_mul_left_right]
    exact hab
  · have e : (a ^ 2 * (b * (2 * a + b)) * (a + b) ^ 2).primeFactors =
        (a * b * (a + b) * (2 * a + b)).primeFactors := by
      ext p
      simp only [Nat.mem_primeFactors]
      constructor
      · rintro ⟨hp, hd, -⟩
        refine ⟨hp, ?_, by positivity⟩
        simp only [hp.dvd_mul, hp.prime.dvd_pow_iff_dvd two_ne_zero] at hd ⊢
        tauto
      · rintro ⟨hp, hd, -⟩
        refine ⟨hp, ?_, by positivity⟩
        simp only [hp.dvd_mul, hp.prime.dvd_pow_iff_dvd two_ne_zero] at hd ⊢
        tauto
    have : naturalRadical (a ^ 2 * (b * (2 * a + b)) * (a + b) ^ 2) =
        naturalRadical (a * b * (a + b) * (2 * a + b)) := by
      unfold naturalRadical; rw [e]
    rw [this]
    exact naturalRadical_mul_le _ _ (by positivity) (by positivity)

/-- Optimising over `n`: the family of slope bounds gives a square-root bound. -/
theorem sqrt_form (x r e C : ℝ) (he : 0 < e) (hr : 0 ≤ r)
    (h : ∀ n : ℕ, x ≤ r / ((n : ℝ) + 1) + (C + 3 * e * n)) :
    x ≤ 2 * Real.sqrt (3 * e * r) + C := by
  set q := Real.sqrt (3 * e * r) with hq
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hqq : q * q = 3 * e * r := Real.mul_self_sqrt (by positivity)
  set s := q / (3 * e) with hs
  have hs0 : 0 ≤ s := by positivity
  have h3e : (0 : ℝ) < 3 * e := by positivity
  have hqs : q * s = r := by
    rw [hs, ← mul_div_assoc, hqq]; field_simp
  have h1 : (⌊s⌋₊ : ℝ) ≤ s := Nat.floor_le hs0
  have h2 : s < (⌊s⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one s
  have hn := h ⌊s⌋₊
  have hpos : (0 : ℝ) < (⌊s⌋₊ : ℝ) + 1 := by positivity
  have hA : r / ((⌊s⌋₊ : ℝ) + 1) ≤ q := by
    rw [div_le_iff₀ hpos]
    nlinarith [mul_le_mul_of_nonneg_left h2.le hq0]
  have hB : 3 * e * (⌊s⌋₊ : ℝ) ≤ q := by
    have : 3 * e * s = q := by rw [hs]; field_simp
    nlinarith [mul_le_mul_of_nonneg_left h1 h3e.le]
  linarith

/-- Slope two plus the descent step with a fixed error gives the square-root form of abc. -/
theorem abc_sqrt_of_descent (e K₀ : ℝ) (he : 0 < e) (hK : 1 ≤ K₀) (hbase : NaturalInequalityAt 1 K₀)
    (hd : DescentAt e) (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) :
    Real.log ((a + b : ℕ) : ℝ) - Real.log (naturalRadical (a * b * (a + b))) ≤
      2 * Real.sqrt (3 * e * Real.log (naturalRadical (a * b * (a + b)))) + Real.log K₀ := by
  have hK0 : (0 : ℝ) < K₀ := by linarith
  have hR : (0 : ℝ) < naturalRadical (a * b * (a + b)) := by
    exact_mod_cast WildForm.naturalRadical_pos _
  have hR1 : (1 : ℝ) ≤ naturalRadical (a * b * (a + b)) := by
    exact_mod_cast WildForm.naturalRadical_pos _
  have hc : (0 : ℝ) < ((a + b : ℕ) : ℝ) := by exact_mod_cast Nat.add_pos_left ha _
  apply sqrt_form _ _ e _ he (Real.log_nonneg hR1)
  intro n
  have h1 := abc_of_descent e K₀ he.le hK hbase hd n a b (a + b) ha hb hab rfl
  have h2 := Real.log_le_log hc h1
  rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos hR _).ne',
    Real.log_mul hK0.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_rpow hR] at h2
  have : (1 + 1 / ((n : ℝ) + 1)) * Real.log (naturalRadical (a * b * (a + b))) =
      Real.log (naturalRadical (a * b * (a + b))) +
        Real.log (naturalRadical (a * b * (a + b))) / ((n : ℝ) + 1) := by ring
  linarith

end Descent


namespace Descent

/-- Weak descent: the companion's radical drops by only a fraction `θ` of the excess.
Slope two still improves at every step: slope `1 + 1/(1 + nθ)` after `n` steps. -/
theorem weak_descent_induction {T : Type*} (h r : T → ℝ) (D : T → T) (θ e C : ℝ) (hθ : 0 < θ)
    (he : 0 ≤ e) (hC : 0 ≤ C)
    (hbase : ∀ t, h t - r t ≤ r t + C)
    (hrad : ∀ t, r (D t) ≤ r t - θ * (h t - r t) + e)
    (hexc : ∀ t, h t - r t - e ≤ h (D t) - r (D t)) :
    ∀ n : ℕ, ∀ t, h t - r t ≤ r t / (1 + n * θ) + (C + 2 * e * n) := by
  intro n
  induction n with
  | zero => intro t; simpa using hbase t
  | succ n ih =>
    intro t
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hκ : (0 : ℝ) < 1 + n * θ := by positivity
    have hκ1 : (0 : ℝ) < 1 + ((n + 1 : ℕ) : ℝ) * θ := by positivity
    have h1 := mul_le_mul_of_nonneg_left (ih (D t)) hκ.le
    rw [mul_add, mul_div_cancel₀ _ hκ.ne'] at h1
    have h2 := mul_le_mul_of_nonneg_left (hexc t) hκ.le
    have h3 := hrad t
    have h4 : 0 ≤ (n : ℝ) * θ * e := by positivity
    have h5 : 0 ≤ (n : ℝ) * θ * C := by positivity
    have h6 : 0 ≤ (n : ℝ) * θ * (n * e) := by positivity
    have h7 : 0 ≤ θ * e := by positivity
    have h8 : 0 ≤ θ * C := by positivity
    have h9 : 0 ≤ θ * (n * e) := by positivity
    have key : (1 + ((n + 1 : ℕ) : ℝ) * θ) * (h t - r t) ≤
        r t + (1 + ((n + 1 : ℕ) : ℝ) * θ) * (C + 2 * e * ((n + 1 : ℕ) : ℝ)) := by
      push_cast
      nlinarith
    have : h t - r t ≤ (r t + (1 + ((n + 1 : ℕ) : ℝ) * θ) * (C + 2 * e * ((n + 1 : ℕ) : ℝ))) /
        (1 + ((n + 1 : ℕ) : ℝ) * θ) := by
      rw [le_div_iff₀ hκ1]; linarith
    calc h t - r t ≤ _ := this
      _ = r t / (1 + ((n + 1 : ℕ) : ℝ) * θ) + (C + 2 * e * ((n + 1 : ℕ) : ℝ)) := by
        field_simp

end Descent


namespace Descent

open AbcInequalityRationals.AbcStatement (naturalRadical NaturalInequalityAt)

/-- The descent step alone gives slope two: the companion's radical is at least `1`. -/
theorem slope_two_of_descent (e : ℝ) (hd : DescentAt e) : NaturalInequalityAt 1 (Real.exp e) := by
  intro a b c ha hb hab hsum
  subst hsum
  obtain ⟨a', b', ha', hb', hab', h1, h2⟩ := hd a b ha hb hab
  have hR : (0 : ℝ) < naturalRadical (a * b * (a + b)) := by
    exact_mod_cast WildForm.naturalRadical_pos _
  have hR' : (1 : ℝ) ≤ naturalRadical (a' * b' * (a' + b')) := by
    exact_mod_cast WildForm.naturalRadical_pos _
  have h0 := Real.log_nonneg hR'
  have hc : (0 : ℝ) < ((a + b : ℕ) : ℝ) := by exact_mod_cast Nat.add_pos_left ha _
  rw [← Real.exp_log hc, Real.rpow_def_of_pos hR, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith

/-- The descent step is the only hypothesis: it gives slope `1 + 1/(n+1)` for every `n`. -/
theorem abc_of_descent_alone (e : ℝ) (he : 0 ≤ e) (hd : DescentAt e) :
    ∀ n : ℕ, NaturalInequalityAt (1 / ((n : ℝ) + 1)) (Real.exp e * Real.exp (3 * e * n)) :=
  abc_of_descent e (Real.exp e) he (Real.one_le_exp he) (slope_two_of_descent e hd) hd

end Descent


namespace Descent

open AbcInequalityRationals.AbcStatement (naturalRadical NaturalInequalityAt)

/-- The descent step alone gives the square-root form. -/
theorem abc_sqrt_of_descent_alone (e : ℝ) (he : 0 < e) (hd : DescentAt e)
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) :
    Real.log ((a + b : ℕ) : ℝ) - Real.log (naturalRadical (a * b * (a + b))) ≤
      2 * Real.sqrt (3 * e * Real.log (naturalRadical (a * b * (a + b)))) + e := by
  have h := abc_sqrt_of_descent e (Real.exp e) he (Real.one_le_exp he.le)
    (slope_two_of_descent e hd) hd a b ha hb hab
  rwa [Real.log_exp] at h

end Descent
