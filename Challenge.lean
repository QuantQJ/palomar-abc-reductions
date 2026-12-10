/-
Copyright 2026 James Campbell Ross Stuart Kerr.
Licensed under the Apache License, Version 2.0 (see LICENSE).
The definitions of the namespace `AbcInequalityRationals` are by Levent Alpöge (see NOTICE).
-/
module

public import Mathlib

/-!
# Challenge: two reductions of the abc inequality

The namespace `AbcInequalityRationals` is the text of Levent Alpöge's file
`AbcInequalityRationals.lean` (sha256 `3272d992967acfe7799c9d401e6b77ae1fe6ff5dc43827cfd61ddfb9d7e8f1af`),
without its `import Mathlib` line and without its last declaration
`theorem statement : Statement := sorry`. That statement is not claimed here.

The five theorems below are stated with proof `sorry`; `Solution.lean` proves them.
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

namespace WildForm

open AbcInequalityRationals.AbcStatement (naturalRadical NaturalInequalityAt tower)

/-- `∏ p ∣ c, p ^ (v_p(c) - 1)`, equal to `c / rad c` for `c ≠ 0`. -/
def wildIndex (c : ℕ) : ℕ := ∏ p ∈ c.primeFactors, p ^ (c.factorization p - 1)

/-- The bound for the wild index of `a + b` in terms of the radicals. -/
def WildFormAt (ε K : ℝ) : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b →
    (wildIndex (a + b) : ℝ) ≤
      K * (naturalRadical (a * b) : ℝ) ^ (1 + ε) * (naturalRadical (a + b) : ℝ) ^ ε

/-- `WildFormAt` with the exponents and constants of `AbcInequalityRationals.Statement`. -/
def WildStatement : Prop := ∀ n : ℕ, WildFormAt (1 / (n + 1)) (tower 3 (12 * n + 90) : ℕ)

/-- The abc inequality of `AbcInequalityRationals` is equivalent to the wild-index bound. -/
theorem statement_iff_wild : AbcInequalityRationals.Statement ↔ WildStatement := sorry

/-- The wild index divides the determinant of every nonsingular relation matrix. -/
theorem wildIndex_dvd_det {t : ℕ} (c : ℕ) (hc0 : c ≠ 0) (hcodd : Odd c) (x : Fin t → ℕ)
    (hx : ∀ j, 2 ≤ x j) (hc : ∀ j, (x j).Coprime c) (M : Matrix (Fin t) (Fin t) ℤ)
    (hdet : M.det ≠ 0)
    (hrel : ∀ i, (∏ j, (ZMod.unitOfCoprime (x j) (hc j)) ^ M i j) ^ 2 = 1)
    (hnw : ∀ p : ℕ, p.Prime → p ∣ c → ∃ j, padicValNat p ((x j) ^ (p - 1) - 1) = 1) :
    wildIndex c ∣ M.det.natAbs := sorry

end WildForm

namespace Descent

open AbcInequalityRationals.AbcStatement (naturalRadical NaturalInequalityAt)

/-- The descent step for coprime triples, with additive error `e` on the logarithmic scale. -/
def DescentAt (e : ℝ) : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b → ∃ a' b' : ℕ, 0 < a' ∧ 0 < b' ∧ a'.Coprime b' ∧
    Real.log (naturalRadical (a' * b' * (a' + b'))) ≤
      2 * Real.log (naturalRadical (a * b * (a + b))) - Real.log ((a + b : ℕ) : ℝ) + e ∧
    Real.log (naturalRadical (a * b * (a + b))) - e ≤ Real.log ((a' + b' : ℕ) : ℝ)

/-- The descent step gives the exponent `1 + 1/(n+1)` for every `n`. -/
theorem abc_of_descent_alone (e : ℝ) (he : 0 ≤ e) (hd : DescentAt e) :
    ∀ n : ℕ, NaturalInequalityAt (1 / ((n : ℝ) + 1)) (Real.exp e * Real.exp (3 * e * n)) := sorry

/-- The descent step gives the square-root form. -/
theorem abc_sqrt_of_descent_alone (e : ℝ) (he : 0 < e) (hd : DescentAt e)
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) :
    Real.log ((a + b : ℕ) : ℝ) - Real.log (naturalRadical (a * b * (a + b))) ≤
      2 * Real.sqrt (3 * e * Real.log (naturalRadical (a * b * (a + b)))) + e := sorry

/-- Weak descent: the radical drops by a fraction `θ` of the excess. -/
theorem weak_descent_induction {T : Type*} (h r : T → ℝ) (D : T → T) (θ e C : ℝ) (hθ : 0 < θ)
    (he : 0 ≤ e) (hC : 0 ≤ C)
    (hbase : ∀ t, h t - r t ≤ r t + C)
    (hrad : ∀ t, r (D t) ≤ r t - θ * (h t - r t) + e)
    (hexc : ∀ t, h t - r t - e ≤ h (D t) - r (D t)) :
    ∀ n : ℕ, ∀ t, h t - r t ≤ r t / (1 + n * θ) + (C + 2 * e * n) := sorry

end Descent
