module

import TauCeti.NumberTheory.ArithmeticFunction.VonMangoldt
import TauCeti.NumberTheory.LSeries.GaussianCutoff.Basic
public import Mathlib.NumberTheory.LSeries.PrimesInAP
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.PowerLevel
import TauCeti.NumberTheory.LSeries.Term
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.NumberTheory.LSeries.Linearity
import Mathlib.Order.CompletePartialOrder
public import Lib.Analytic.PrimeNumberTheorem.LFunctionGrowth
import Lib.Analytic.EntireLFunction

/-!
# Primes congruent to `1` modulo `M ^ k` with logarithm in a prescribed window

Let `4 ∣ M` and let `A` be fixed. For large `W` there is a prime `p ≡ 1` modulo `M ^ k` with `log p`
in `[U, U + W]`, uniformly for `1 < k`, `M ^ k ≤ W ^ A` and `W ≤ U ≤ W ^ A`
(`New.exists_prime_modEq_one_log_mem`).

The characters modulo `M ^ k` with trivial square come from the fixed modulus `M ^ 2`, so the
zero-free region gives a disc about `1` without zeros, uniformly in `k`. Newman's contour argument
on its boundary yields the prime.

Notions from other files:
* `entireL χ` is `L(s, χ)`, times `s - 1` if `χ` is principal;
* `regularL χ` is `L(s, χ)`, times `(s - 1) / s` if `χ` is principal.

## Relation to the literature

Known result: primes congruent to `1` modulo `M ^ k` with logarithm in a prescribed window. It is a
consequence of the Siegel–Walfisz theorem. Only one prime is found, in a long window, and only for
moduli that are powers of a fixed multiple of `4`. Source: Montgomery and Vaughan, Multiplicative
Number Theory I, 2007, Cor. 11.19.
-/

@[expose] public section

/-!
## Primes congruent to 1 mod M^k in a logarithmic window via Newman's method
-/

section AuxiliaryPrimes

open ArithmeticFunction DirichletCharacter Complex Set Filter MeasureTheory LSeries Finset Real
  Topology vonMangoldt Chebyshev ZMod MulChar

/-- For fixed `M ≠ 0` and `A`, for all large `X` the following holds for every `k`, every
Dirichlet character `χ` mod `M ^ k` with `M ^ k ≤ X ^ A`, and every `s` with `|s - 1| ≤ 1 / X`:
`entireL χ s ≠ 0` and `|logDeriv (entireL χ) s| ≤ X`. Here `entireL χ` is the entire function equal
to `L(s, χ)` for non-principal `χ`, and to the continuation of `(s - 1) L(s, χ)` for principal `χ`.
Tau Ceti handles the level descent and zero-free region directly. -/
lemma New.eventually_norm_logDeriv_entireL_le_near_one (A : ℕ) {M : ℕ} [NeZero M] :
    ∀ᶠ X : ℝ in atTop, ∀ k : ℕ, ∀ (χ : DirichletCharacter ℂ (M ^ k)) (s : ℂ),
      (M : ℝ) ^ k ≤ X ^ A → ‖s - 1‖ ≤ X⁻¹ → entireL χ s ≠ 0 ∧ ‖logDeriv (entireL χ) s‖ ≤ X := by
  filter_upwards [DirichletCharacter.eventually_norm_logDeriv_entireLFunction_le_near_one M A]
    with X hX k χ s hq hs
  have h_eq : entireL χ = χ.entireLFunction := by
    by_cases hχ : χ = 1
    · subst hχ; simp [entireL]
    · simp [entireL, entireLFunction_of_ne_one, hχ]
  rw [h_eq]
  exact (hX k hq χ s (by simpa [one_div] using hs)).imp_right (·.trans (min_le_left _ _))

open scoped Classical in
/-- For `0 < re z` the Dirichlet series of `Λ` on the class `1` mod `q` has at `1 + z` the sum
`(1 - z * ∑ χ, L_χ'/L_χ (1 + z)) / φ(q) / z`. Here `L_χ = entireL χ` is `L(s, χ)` with the pole
removed. -/
lemma New.hasSum_residueClass_one (q : ℕ) [NeZero q] {z : ℂ} (hz : 0 < z.re) :
    LSeriesHasSum (fun n : ℕ ↦ residueClass (1 : ZMod q) n) (1 + z)
      ((1 - z * ∑ χ : DirichletCharacter ℂ q, logDeriv (entireL χ) (1 + z)) / q.totient / z) := by
  -- Use orthogonality of characters; the pole term `1 / z` comes from `χ = 1`.
  have h_re : 1 < (1 + z).re := by simpa using hz
  have h_coeff : (fun n : ℕ ↦ (residueClass (1 : ZMod q) n : ℂ)) =
      (q.totient : ℂ)⁻¹ • ∑ χ : DirichletCharacter ℂ q, fun n : ℕ ↦ χ n * vonMangoldt n := by
    ext n
    simp [residueClass_apply]
  have h_value : (1 - z * ∑ χ : DirichletCharacter ℂ q, logDeriv (entireL χ) (1 + z)) / q.totient /
      z = (q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q,
        ((if χ = 1 then 1 else 0) / (1 + z - 1) - logDeriv (entireL χ) (1 + z)) := by
    simp [ite_div]
    field_simp [ne_zero_of_re_pos hz]
  rw [h_coeff, h_value]
  exact (LSeriesHasSum.sum fun χ _ ↦ LSeriesHasSum_mul_vonMangoldt χ h_re).smul _

/-- There are `φ(q) ≥ 1` characters mod `q`, so `‖1 - ∑ χ, z * c χ‖ ≤ 2 φ(q)` if each term of the
sum has norm at most `1`. -/
lemma New.norm_one_sub_mul_sum_div_totient_le {q : ℕ} [NeZero q] {z : ℂ}
    {c : DirichletCharacter ℂ q → ℂ} (hc : ∀ χ : DirichletCharacter ℂ q, ‖z * c χ‖ ≤ 1) :
    ‖(1 - z * ∑ χ : DirichletCharacter ℂ q, c χ) / q.totient‖ ≤ 2 := by
  rw [Finset.mul_sum, ← norm_neg, neg_div', neg_sub]
  simpa only [one_add_one_eq_two] using norm_sum_dirichletCharacter_sub_one_div_totient_le hc

section Circle

variable {a : ℕ → ℝ} {b : ℕ → ℂ} {F : ℂ → ℂ} {X U C : ℝ}

/-- Let `a ≥ 0` have the Dirichlet series `F z / z` at `1 + z` for `0 < re z`, with `‖F‖ ≤ 2` on
`‖z‖ ≤ 1 / X`, and let the series of `b` at `3 / 4` have absolute sum `C ≤ X`, where `200 ≤ X` and
`X² ≤ U`. If on a set of `n` the terms of the series of `a` at `1 + z` are at most `e ^ E` times
the sum of those of `a` at `1 + 1 / U` and those of `b` at `3 / 4`, then this part of the series is
at most `3 U e ^ E`. -/
lemma New.norm_le_of_term_le_majorant (ha : ∀ n : ℕ, 0 ≤ a n)
    (h_series : ∀ z : ℂ, 0 < z.re → LSeriesHasSum (fun n : ℕ ↦ (a n : ℂ)) (1 + z) (F z / z))
    (hF : ∀ z : ℂ, ‖z‖ ≤ X⁻¹ → ‖F z‖ ≤ 2) (hC : HasSum (fun n : ℕ ↦ ‖term b (1 + -4⁻¹) n‖) C)
    (hCX : C ≤ X) (hX : 200 ≤ X) (hU : X ^ 2 ≤ U) {z S : ℂ} {E : ℝ} {s : Set ℕ}
    (hS : HasSum (fun n : s ↦ term (fun n : ℕ ↦ (a n : ℂ)) (1 + z) n) S)
    (h_le : ∀ n ∈ s, ‖term (fun n : ℕ ↦ (a n : ℂ)) (1 + z) n‖ ≤
      rexp E * (‖term (fun n : ℕ ↦ (a n : ℂ)) (1 + (U⁻¹ : ℝ)) n‖ + ‖term b (1 + -4⁻¹) n‖)) :
    ‖S‖ ≤ rexp E * (3 * U) := by
  -- The whole series of `a` at `1 + 1 / U` is `U F (1 / U) ≤ 2 U`.
  have hXU : X ≤ U := by nlinarith
  have hU_pos : 0 < U := by linarith
  have hX_pos' : 0 < X := by linarith
  have h_norm : HasSum (fun n : ℕ ↦ (‖term (fun n : ℕ ↦ (a n : ℂ)) (1 + (U⁻¹ : ℝ)) n‖ : ℂ))
      (F (U⁻¹ : ℝ) / (U⁻¹ : ℝ)) := by
    refine (h_series _ (by simpa using hU_pos)).congr_fun fun n ↦ ?_
    -- The order on `ℂ` is not in scope, so the two facts `0 ≤ _` in `ℂ` are left to `mod_cast`.
    exact norm_of_nonneg' (mod_cast term_nonneg (mod_cast ha n) (1 + U⁻¹))
  have h_total : (F (U⁻¹ : ℝ) / (U⁻¹ : ℝ)).re ≤ 2 * U := by
    have h_abs : ‖((U⁻¹ : ℝ) : ℂ)‖ = U⁻¹ := by simp [hU_pos.le]
    grw [re_le_norm, norm_div, hF _ (h_abs.trans_le (inv_anti₀ hX_pos' hXU)), h_abs, div_inv_eq_mul]
  have h_part : HasSum (s.indicator (term (fun n : ℕ ↦ (a n : ℂ)) (1 + z))) S :=
    hasSum_subtype_iff_indicator.1 hS
  have h_bound (n : ℕ) : ‖s.indicator (term (fun n : ℕ ↦ (a n : ℂ)) (1 + z)) n‖ ≤
      rexp E * (‖term (fun n : ℕ ↦ (a n : ℂ)) (1 + (U⁻¹ : ℝ)) n‖ + ‖term b (1 + -4⁻¹) n‖) := by
    rw [norm_indicator_eq_indicator_norm]
    exact indicator_le' h_le (fun _ _ ↦ by positivity) n
  calc
    ‖S‖ ≤ rexp E * ((F (U⁻¹ : ℝ) / (U⁻¹ : ℝ)).re + C) :=
      h_part.norm_le_of_bounded (((hasSum_re h_norm).add hC).mul_left _) h_bound
    _ ≤ rexp E * (3 * U) := by
      gcongr
      linarith

/-- Pointwise majorant bound for tail indices `n ≥ e^U` when `U⁻¹ ≤ Re z` and `‖z‖ ≤ 1 / 200`.
Inside the window `U ≤ log n ≤ U + X ^ 2`, `log n * (-1 / 4 - Re z) ≤ E`, so the `a`-term at
`1 + z` is at most `e^E` times the `b`-term at `3 / 4`; beyond the window `log n > U + t`, the
comparison against the series at `1 + U⁻¹` applies directly. -/
private lemma norm_term_le_of_notMem_range_ceil_exp (hU : X ^ 2 ≤ U) (hU_pos : 0 < U)
    (h_window : ∀ n : ℕ, Real.log n ∈ Set.Icc U (U + X ^ 2) → ‖(a n : ℂ)‖ ≤ ‖b n‖) {z : ℂ}
    {E t : ℝ} (hz_small : ‖z‖ ≤ 200⁻¹) (ht_le : t ≤ X ^ 2) (hE : 2 - (U + t) * z.re ≤ E)
    (h_right : U⁻¹ ≤ z.re) (h_pos : 0 < z.re)
    (h_term_le_sum : ∀ {n : ℕ}, Real.log n * (U⁻¹ - z.re) ≤ (U + t) * (U⁻¹ - z.re) →
      ‖term (fun n : ℕ ↦ (a n : ℂ)) (1 + z) n‖ ≤ rexp E *
        (‖term (fun n : ℕ ↦ (a n : ℂ)) (1 + (U⁻¹ : ℝ)) n‖ + ‖term b (1 + -4⁻¹) n‖))
    {n : ℕ} (hn : n ∉ Finset.range ⌈rexp U⌉₊) :
    ‖term (fun n : ℕ ↦ (a n : ℂ)) (1 + z) n‖ ≤ rexp E *
      (‖term (fun n : ℕ ↦ (a n : ℂ)) (1 + (U⁻¹ : ℝ)) n‖ + ‖term b (1 + -4⁻¹) n‖) := by
  have hn_ge : rexp U ≤ n := Nat.ceil_le.1 (not_lt.1 (mt Finset.mem_range.2 hn))
  have h_log : U ≤ Real.log n := (le_log_iff_exp_le (U.exp_pos.trans_le hn_ge)).2 hn_ge
  rcases le_total (Real.log n) (U + X ^ 2) with h_in | h_out
  · -- In the window compare with the series of `b`.
    have ht_re : t * z.re ≤ U * 200⁻¹ :=
      mul_le_mul (ht_le.trans hU) (z.re_le_norm.trans hz_small) h_pos.le hU_pos.le
    have h_exponent_le : Real.log n * (-4⁻¹ - z.re) ≤ E := by
      have h_move : Real.log n * (-4⁻¹ - z.re) ≤ U * (-4⁻¹ - z.re) :=
        mul_le_mul_of_nonpos_right h_log (by linarith)
      linarith
    grw [← norm_term_le (f := fun n : ℕ ↦ (a n : ℂ)) (g := b) _ (h_window n ⟨h_log, h_in⟩),
      TauCeti.LSeries.norm_term_le_exp_mul _ (s := 1 + z) (w := 1 + -4⁻¹)
        (by simpa [Complex.add_re] using h_exponent_le)]
    simp [exp_pos]
  · -- Beyond the window we have `log n ≥ U + X² ≥ U + t`.
    exact h_term_le_sum (mul_le_mul_of_nonpos_right (by linarith) (sub_nonpos.2 h_right))

/-- Let `a : ℕ → ℝ` satisfy `0 ≤ a n` for every `n : ℕ` and let `F : ℂ → ℂ` be such that `a` has
Dirichlet series `F w / w` at `1 + w` for every `w : ℂ` with `0 < w.re`, with `‖F w‖ ≤ 2` for
every `w : ℂ` with `‖w‖ ≤ X⁻¹`. Let `b : ℕ → ℂ` have absolute series sum `C ≤ X` at `1 + (-4⁻¹)`,
where `200 ≤ X`, `X ^ 2 ≤ U`, `0 < U`, and `‖(a n : ℂ)‖ ≤ ‖b n‖` for every `n : ℕ` with
`Real.log n ∈ Set.Icc U (U + X ^ 2)`. Let `z : ℂ` satisfy `‖z‖ ≤ 200⁻¹` and `U⁻¹ ≤ z.re`, and let
`E`, `t : ℝ` satisfy `t ≤ X ^ 2` and `2 - (U + t) * z.re ≤ E`. Suppose every `n : ℕ` with
`Real.log n * (U⁻¹ - z.re) ≤ (U + t) * (U⁻¹ - z.re)` satisfies
`‖term (fun k ↦ (a k : ℂ)) (1 + z) n‖ ≤ rexp E * (‖term (fun k ↦ (a k : ℂ)) (1 + U⁻¹) n‖ +
‖term b (1 + -4⁻¹) n‖)`. Then
`‖F z - z * ∑ n ∈ .range ⌈rexp U⌉₊, term (fun k ↦ (a k : ℂ)) (1 + z) n‖ ≤ rexp E * (3 * U)`. -/
private lemma New.norm_sub_mul_sum_term_le_of_inv_le_re (ha : ∀ n : ℕ, 0 ≤ a n)
    (h_series : ∀ z : ℂ, 0 < z.re → LSeriesHasSum (fun n : ℕ ↦ (a n : ℂ)) (1 + z) (F z / z))
    (hF : ∀ z : ℂ, ‖z‖ ≤ X⁻¹ → ‖F z‖ ≤ 2) (hC : HasSum (fun n : ℕ ↦ ‖term b (1 + -4⁻¹) n‖) C)
    (hCX : C ≤ X) (hX : 200 ≤ X) (hU : X ^ 2 ≤ U) (hU_pos : 0 < U)
    (h_window : ∀ n : ℕ, Real.log n ∈ Set.Icc U (U + X ^ 2) → ‖(a n : ℂ)‖ ≤ ‖b n‖) {z : ℂ}
    {E t : ℝ} (hz_small : ‖z‖ ≤ 200⁻¹) (ht_le : t ≤ X ^ 2) (hE : 2 - (U + t) * z.re ≤ E)
    (h_right : U⁻¹ ≤ z.re)
    (h_term_le_sum : ∀ {n : ℕ}, Real.log n * (U⁻¹ - z.re) ≤ (U + t) * (U⁻¹ - z.re) →
      ‖term (fun n : ℕ ↦ (a n : ℂ)) (1 + z) n‖ ≤ rexp E *
        (‖term (fun n : ℕ ↦ (a n : ℂ)) (1 + (U⁻¹ : ℝ)) n‖ + ‖term b (1 + -4⁻¹) n‖)) :
    ‖F z - z * ∑ n ∈ .range ⌈rexp U⌉₊, term (fun n : ℕ ↦ (a n : ℂ)) (1 + z) n‖ ≤
      rexp E * (3 * U) := by
  -- If `re z ≥ 1 / U`, then `F z - z P` is `z` times the tail `n ≥ e ^ U` of the series.
  set P : ℂ := ∑ n ∈ .range ⌈rexp U⌉₊, term (fun n : ℕ ↦ (a n : ℂ)) (1 + z) n
  have h_pos : 0 < z.re := (inv_pos.2 hU_pos).trans_le h_right
  have h_tail : ‖F z / z - P‖ ≤ rexp E * (3 * U) :=
    norm_le_of_term_le_majorant ha h_series hF hC hCX hX hU
      (s := {n | n ∉ Finset.range ⌈rexp U⌉₊})
      ((Finset.hasSum_iff_compl _).1 (h_series z h_pos)) fun _ hn ↦
        norm_term_le_of_notMem_range_ceil_exp hU hU_pos h_window hz_small ht_le hE h_right h_pos
          h_term_le_sum hn
  calc
    ‖F z - z * P‖ = ‖z * (F z / z - P)‖ := by
      rw [mul_sub, mul_div_cancel₀ _ (ne_zero_of_re_pos h_pos)]
    _ ≤ rexp E * (3 * U) := by grw [norm_mul, h_tail, show ‖z‖ ≤ 1 by linarith, one_mul]

/-- The `re z ≤ 1 / U` case of `New.norm_sub_mul_sum_term_le`. Under the same hypotheses on `a`,
`b`, `F`, `C`, `X`, `U` (with `200 ≤ X`, `X ^ 2 ≤ U`, `0 < U`), let `z : ℂ` satisfy `‖z‖ ≤ X⁻¹`,
`‖z‖ ≤ 200⁻¹`, and `z.re ≤ U⁻¹`, and let `E`, `t : ℝ` satisfy `0 ≤ t`, `t * U⁻¹ ≤ 1`, and
`2 - (U + t) * z.re ≤ E`. Suppose every `n : ℕ` with
`Real.log n * (U⁻¹ - z.re) ≤ (U + t) * (U⁻¹ - z.re)` satisfies
`‖term (fun k ↦ (a k : ℂ)) (1 + z) n‖ ≤ rexp E * (‖term (fun k ↦ (a k : ℂ)) (1 + U⁻¹) n‖ +
‖term b (1 + -4⁻¹) n‖)`. Then `E ≥ 0`, and bounding `F z` and the finite sum `P` separately gives
`‖F z - z * ∑ n ∈ .range ⌈rexp U⌉₊, term (fun k ↦ (a k : ℂ)) (1 + z) n‖ ≤ rexp E * (3 * U)`. -/
private lemma New.norm_sub_mul_sum_term_le_of_re_le_inv (ha : ∀ n : ℕ, 0 ≤ a n)
    (h_series : ∀ z : ℂ, 0 < z.re → LSeriesHasSum (fun n : ℕ ↦ (a n : ℂ)) (1 + z) (F z / z))
    (hF : ∀ z : ℂ, ‖z‖ ≤ X⁻¹ → ‖F z‖ ≤ 2) (hC : HasSum (fun n : ℕ ↦ ‖term b (1 + -4⁻¹) n‖) C)
    (hCX : C ≤ X) (hX : 200 ≤ X) (hU : X ^ 2 ≤ U) (hU_pos : 0 < U) (h_unit : U * U⁻¹ = 1)
    {z : ℂ} {E t : ℝ} (hz_le : ‖z‖ ≤ X⁻¹) (hz_small : ‖z‖ ≤ 200⁻¹) (ht_nonneg : 0 ≤ t)
    (h_shift : t * U⁻¹ ≤ 1) (hE : 2 - (U + t) * z.re ≤ E) (h_left : z.re ≤ U⁻¹)
    (h_term_le_sum : ∀ {n : ℕ}, Real.log n * (U⁻¹ - z.re) ≤ (U + t) * (U⁻¹ - z.re) →
      ‖term (fun n : ℕ ↦ (a n : ℂ)) (1 + z) n‖ ≤ rexp E *
        (‖term (fun n : ℕ ↦ (a n : ℂ)) (1 + (U⁻¹ : ℝ)) n‖ + ‖term b (1 + -4⁻¹) n‖)) :
    ‖F z - z * ∑ n ∈ .range ⌈rexp U⌉₊, term (fun n : ℕ ↦ (a n : ℂ)) (1 + z) n‖ ≤
      rexp E * (3 * U) := by
  -- If `re z ≤ 1 / U`, then `E ≥ 0`, and we bound `F` and the finite sum `P` separately.
  set P : ℂ := ∑ n ∈ .range ⌈rexp U⌉₊, term (fun n : ℕ ↦ (a n : ℂ)) (1 + z) n
  have hU_re : U * z.re ≤ 1 := (mul_le_mul_of_nonneg_left h_left hU_pos.le).trans_eq h_unit
  have ht_re : t * z.re ≤ 1 := (mul_le_mul_of_nonneg_left h_left ht_nonneg).trans h_shift
  have hE_nonneg : 0 ≤ E := by linarith
  have hP : ‖P‖ ≤ rexp E * (3 * U) := by
    refine norm_le_of_term_le_majorant ha h_series hF hC hCX hX hU (Finset.hasSum ..) fun n hn ↦
      h_term_le_sum ?_
    have hn_lt : n < rexp U := Nat.lt_ceil.1 (mem_range.1 hn)
    have h_log : Real.log n ≤ U := by
      obtain rfl | hn_pos := n.eq_zero_or_pos
      · simpa using hU_pos.le
      · exact ((log_lt_iff_lt_exp (mod_cast hn_pos)).2 hn_lt).le
    exact mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.2 h_left)
  calc
    ‖F z - z * P‖ ≤ ‖F z‖ + ‖z‖ * ‖P‖ := by grw [norm_sub_le, norm_mul]
    _ ≤ 2 + 200⁻¹ * (rexp E * (3 * U)) := by grw [hF z hz_le, hz_small, hP]
    _ ≤ rexp E * (3 * U) := by nlinarith only [E.one_le_exp hE_nonneg, hU, hX]

/-- The bound on the circle in Newman's method. Let `a ≥ 0` have the Dirichlet series `F z / z` at
`1 + z` for `0 < re z` (here `term a s n` is the summand `a n / n ^ s`), with `‖F‖ ≤ 2` on
`‖z‖ ≤ 1 / X`. Let the series of `b` at `3 / 4` have absolute sum `C ≤ X`, let `200 ≤ X` and
`X² ≤ U`, and let `|a n| ≤ |b n|` whenever `log n` lies in `[U, U + X²]`. Then on `‖z‖ = 1 / X` we
have `‖F z - z P z‖ ≤ 3 U e ^ E`, where `P z` is the part with `n < e ^ U` of the series of `a`
and `E` is the real part of `2 - U z - X (1 + X z)² / 4`. -/
lemma New.norm_sub_mul_sum_term_le (ha : ∀ n : ℕ, 0 ≤ a n)
    (h_series : ∀ z : ℂ, 0 < z.re → LSeriesHasSum (fun n : ℕ ↦ (a n : ℂ)) (1 + z) (F z / z))
    (hF : ∀ z : ℂ, ‖z‖ ≤ X⁻¹ → ‖F z‖ ≤ 2) (hC : HasSum (fun n : ℕ ↦ ‖term b (1 + -4⁻¹) n‖) C)
    (hCX : C ≤ X) (hX : 200 ≤ X) (hU : X ^ 2 ≤ U)
    (h_window : ∀ n : ℕ, Real.log n ∈ Set.Icc U (U + X ^ 2) → ‖(a n : ℂ)‖ ≤ ‖b n‖) {z : ℂ}
    (hz : ‖z‖ = X⁻¹) :
    ‖F z - z * ∑ n ∈ .range ⌈rexp U⌉₊, term (fun n : ℕ ↦ (a n : ℂ)) (1 + z) n‖ ≤
      rexp (2 - U * z - 4⁻¹ * X * (1 + X * z) ^ 2 : ℂ).re * (3 * U) := by
  have hX_pos : 0 < X := by linarith
  have hU_pos : 0 < U := (pow_pos hX_pos 2).trans_le hU
  have hz_small : ‖z‖ ≤ 200⁻¹ := hz.trans_le (inv_anti₀ (by simp) hX)
  set E : ℝ := (2 - U * z - 4⁻¹ * X * (1 + X * z) ^ 2 : ℂ).re
  -- On the circle the Gaussian factor shifts the cut from `U` to a point `U + t` of the window.
  -- `re z ≤ 1 / U` is handled by `norm_sub_mul_sum_term_le_of_re_le_inv`, and `re z ≥ 1 / U` by
  -- `norm_sub_mul_sum_term_le_of_inv_le_re`.
  have hz_scaled : ‖(X : ℂ) * z‖ = 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hX_pos.le, hz, mul_inv_cancel₀ hX_pos.ne']
  let t := TauCeti.LSeries.gaussianShift X z
  obtain ⟨ht_nonneg, ht_le⟩ := TauCeti.LSeries.gaussianShift_mem_Icc hz_scaled.le
  have hE : 2 - (U + t) * z.re ≤ E := by
    have h := TauCeti.LSeries.norm_exp_gaussian_eq hz_scaled U
    rw [Complex.norm_exp, Real.exp_eq_exp] at h
    have h_neg : (2 - U * z - 4⁻¹ * X * (1 + X * z) ^ 2 : ℂ) =
        -((U : ℂ) * z + (X : ℂ) / 4 * (1 + X * z) ^ 2 - 2) := by ring
    show _ ≤ (2 - U * z - 4⁻¹ * X * (1 + X * z) ^ 2 : ℂ).re
    rw [h_neg, Complex.neg_re, h]
    exact (neg_sub _ _).symm.le
  have h_unit : U * U⁻¹ = 1 := mul_inv_cancel₀ hU_pos.ne'
  have h_shift : t * U⁻¹ ≤ 1 := (div_le_one hU_pos).2 (ht_le.trans hU)
  have h_term_le_sum {n : ℕ}
      (h_move : Real.log n * (U⁻¹ - z.re) ≤ (U + t) * (U⁻¹ - z.re)) :
      ‖term (fun n : ℕ ↦ (a n : ℂ)) (1 + z) n‖ ≤ rexp E *
        (‖term (fun n : ℕ ↦ (a n : ℂ)) (1 + (U⁻¹ : ℝ)) n‖ + ‖term b (1 + -4⁻¹) n‖) := by
    refine (TauCeti.LSeries.norm_term_le_exp_mul _ (s := 1 + z) (w := 1 + (U⁻¹ : ℝ)) ?_).trans
      (by gcongr; simp)
    simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re]
    linarith only [h_move, h_unit, h_shift, hE]
  rcases le_total z.re U⁻¹ with h_left | h_right
  · exact norm_sub_mul_sum_term_le_of_re_le_inv ha h_series hF hC hCX hX hU hU_pos h_unit hz.le
      hz_small ht_nonneg h_shift hE h_left h_term_le_sum
  · exact norm_sub_mul_sum_term_le_of_inv_le_re ha h_series hF hC hCX hX hU hU_pos h_window hz_small
      ht_le hE h_right h_term_le_sum

end Circle

/-- The function `F z - z P z` of Newman's method is analytic on a disc on which no
`entireL χ (1 + z)` vanishes: here `F z = (1 - z * ∑ χ, L_χ'/L_χ (1 + z)) / φ(q)`, with
`L_χ = entireL χ`, and `P z` is the part with `n < N` of the Dirichlet series at `1 + z` of `Λ` on
the class `1` mod `q` (`residueClass`). -/
lemma New.analyticOnNhd_sub_mul_sum_term (q : ℕ) [NeZero q] (N : ℕ) {r : ℝ}
    (h_ne : ∀ z : ℂ, ‖z‖ ≤ r → ∀ χ : DirichletCharacter ℂ q, entireL χ (1 + z) ≠ 0) :
    AnalyticOnNhd ℂ (fun z : ℂ ↦
      (1 - z * ∑ χ : DirichletCharacter ℂ q, logDeriv (entireL χ) (1 + z)) / q.totient -
        z * ∑ n ∈ .range N, term (fun n : ℕ ↦ (residueClass (1 : ZMod q) n : ℂ)) (1 + z) n)
      (Metric.closedBall 0 r) := by
  intro z hz
  have h_term (i : ℕ) : AnalyticAt ℂ
      (fun s : ℂ ↦ term (fun n : ℕ ↦ (residueClass (1 : ZMod q) n : ℂ)) s i) (1 + z) :=
    Differentiable.analyticAt (fun s ↦ (hasDerivAt_term _ i s).differentiableAt) _
  fun_prop (disch := simp_all) [logDeriv]

/-- The maximum-modulus bound at `0` in Newman's method. Let `0 < X`, `f` analytic on the closed
disc `‖z‖ ≤ 1 / X`, and `‖f z‖ ≤ e ^ Re (2 - U z - X (1 + X z)² / 4) * B` on the circle
`‖z‖ = 1 / X`. Then `‖f 0‖ * e ^ (X / 4) / e² ≤ B`. -/
private lemma New.norm_apply_zero_mul_rexp_le_of_norm_le {f : ℂ → ℂ} {X U B : ℝ} (hX : 0 < X)
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall 0 X⁻¹))
    (h_circle : ∀ z : ℂ, ‖z‖ = X⁻¹ →
      ‖f z‖ ≤ rexp (2 - U * z - 4⁻¹ * X * (1 + X * z) ^ 2 : ℂ).re * B) :
    ‖f 0‖ * rexp (4⁻¹ * X) / rexp 2 ≤ B := by
  let G (z : ℂ) : ℂ := f z / (2 - U * z - 4⁻¹ * X * (1 + X * z) ^ 2).exp
  have hG : AnalyticOnNhd ℂ G (Metric.closedBall 0 X⁻¹) := fun s hs ↦
    (hf s hs).div (by fun_prop) (Complex.exp_ne_zero _)
  have h_zero : ‖G 0‖ ≤ B :=
    norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
      (hG.differentiableOn.diffContOnCl_ball le_rfl)
      (fun z hz ↦ by
        rw [norm_div, norm_exp, div_le_iff₀' (by bound)]
        exact h_circle z (by simpa using Metric.frontier_ball_subset_sphere hz))
      (subset_closure (Metric.mem_ball_self (inv_pos.2 hX)))
  have h_value : ‖G 0‖ = ‖f 0‖ * rexp (4⁻¹ * X) / rexp 2 := by
    simp [G, norm_exp, Real.exp_sub, field]
  rwa [h_value] at h_zero

/-- The von Mangoldt function restricted to non-prime natural numbers, as a complex-valued
arithmetic function. -/
private noncomputable def New.nonprimeVonMangoldt (n : ℕ) : ℂ :=
  ↑(if n.Prime then 0 else vonMangoldt n : ℝ)

/-- The Dirichlet series of the von Mangoldt function on non-primes converges absolutely at
`1 + -4⁻¹ = 3 / 4`. -/
private lemma New.summable_norm_term_nonprimeVonMangoldt :
    Summable fun n ↦ ‖term nonprimeVonMangoldt (1 + -4⁻¹) n‖ := by
  refine (vonMangoldt.summable_nonprime_div_rpow (σ := (1 + -(4 : ℂ)⁻¹).re)
    (by norm_num [Complex.inv_re, Complex.normSq_apply])).congr fun n ↦ ?_
  rw [norm_term_eq]
  by_cases hn : n = 0
  · simp [hn]
  simp [nonprimeVonMangoldt, hn, apply_ite, abs_of_nonneg vonMangoldt_nonneg]

/-- Let `200 ≤ X`, `X ^ 2 ≤ U`, and `C ≤ X`, where `C` is the absolute sum of the
Dirichlet series of `nonprimeVonMangoldt` at `1 + -4⁻¹ = 3 / 4`. If no prime `p ≡ 1 [MOD q]` has
`Real.log p` in the window `[U, U + X ^ 2]`, and on the disc `‖z‖ ≤ X⁻¹` every `entireL χ (1 + z)`
is nonzero with `‖logDeriv (entireL χ) (1 + z)‖ ≤ X`, then Newman's maximum-modulus bound forces
`e ^ (X / 4) / e ^ 2 / φ(q) ≤ 3 * U`. -/
private lemma New.rexp_div_totient_le_of_no_prime {q : ℕ} [NeZero q] {X U C : ℝ}
    (hX200 : 200 ≤ X) (hWU : X ^ 2 ≤ U)
    (hC : HasSum (fun n ↦ ‖term nonprimeVonMangoldt (1 + -4⁻¹) n‖) C) (hXC : C ≤ X)
    (h_disc : ∀ {z : ℂ}, ‖z‖ ≤ X⁻¹ → ∀ χ : DirichletCharacter ℂ q,
      entireL χ (1 + z) ≠ 0 ∧ ‖logDeriv (entireL χ) (1 + z)‖ ≤ X)
    (h_none : ∀ p : ℕ, p.Prime → (p : ZMod q) = 1 → Real.log p ∉ Set.Icc U (U + X ^ 2)) :
    rexp (4⁻¹ * X) / rexp 2 / q.totient ≤ 3 * U := by
  have hX : 0 < X := lt_of_lt_of_le (by norm_num) hX200
  let a (n : ℕ) : ℂ := residueClass (1 : ZMod q) n
  let F (z : ℂ) : ℂ :=
    (1 - z * ∑ χ : DirichletCharacter ℂ q, logDeriv (entireL χ) (1 + z)) / q.totient
  have h_series (z : ℂ) (hz : 0 < z.re) : LSeriesHasSum a (1 + z) (F z / z) :=
    hasSum_residueClass_one q hz
  -- For `‖z‖ ≤ 1 / X` each `z * logDeriv (entireL χ)` has norm at most `1`, so `‖F‖ ≤ 2`.
  have hF (z : ℂ) (hz : ‖z‖ ≤ X⁻¹) : ‖F z‖ ≤ 2 := norm_one_sub_mul_sum_div_totient_le fun χ ↦ by
    grw [norm_mul, hz, (h_disc hz χ).2, inv_mul_cancel₀ hX.ne']
  -- The maximum modulus principle bounds the value at zero by the bound on the circle.
  have h_bound := norm_apply_zero_mul_rexp_le_of_norm_le (B := 3 * U) hX
    (analyticOnNhd_sub_mul_sum_term q ⌈U.exp⌉₊ fun z hz χ ↦ (h_disc hz χ).1)
    fun z hz ↦ norm_sub_mul_sum_term_le (residueClass_nonneg _) h_series hF hC hXC hX200 hWU
      (fun n hn ↦ by
        -- In the window no `n ≡ 1` is prime, so `Λ` on the class is at most `Λ` on the
        -- non-primes.
        by_cases h_prime : n.Prime
        · have h_class : (n : ZMod q) ≠ 1 := fun h ↦ h_none n h_prime h hn
          simp [residueClass, h_class]
        · simpa [nonprimeVonMangoldt, h_prime, abs_of_nonneg, residueClass_nonneg] using
            residueClass_le (1 : ZMod q) n) hz
  simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h_bound

/-- Let `M ≠ 0` and `A` be fixed. For all large `W` there is a prime `p ≡ 1` mod `M ^ k` with
`U ≤ log p ≤ U + W`, whenever `1 < k`, `M ^ k ≤ W ^ A` and `W ≤ U ≤ W ^ A`. This is a consequence
of the Siegel–Walfisz theorem, proved here directly by Newman's contour method.

This is a special case of [Strömbergsson, *Analytic Number Theory -- Lecture Notes Based on
Davenport's Book* (§16.2, Theorem 16.4 (Siegel-Walfisz), p. 241)][strombergsson2023]. The proof
follows [Zagier, *Newman's Short Proof of the Prime Number Theorem*
(Proof of the Analytic Theorem, p. 707)][zagier1997]. -/
theorem New.exists_prime_modEq_one_log_mem (M A : ℕ) [NeZero M] :
    ∀ᶠ W : ℝ in atTop, ∀ k : ℕ, 1 < k → (M : ℝ) ^ k ≤ W ^ A → ∀ U : ℝ, U ∈ Set.Icc W (W ^ A) →
      ∃ p : ℕ, p.Prime ∧ p ≡ 1 [MOD M ^ k] ∧ Real.log p ∈ Set.Icc U (U + W) := by
  -- Write `W = X ^ 2`, `q = M ^ k`. Let `F z / z` be the Dirichlet series of `Λ` on `1 mod q` at
  -- `1 + z`, and `P` its part with `n < e ^ U`. If the window has no prime, `F z - z P z` over
  -- `exp (2 - U z - X (1 + X z)² / 4)` is at most `3 U` on `‖z‖ = 1 / X`, yet of size
  -- `e ^ (X / 4 - 2) / φ(q)` at `0`.
  obtain ⟨C, hC⟩ := summable_norm_term_nonprimeVonMangoldt
  -- Take `X` large: `q, U ≤ X ^ (2 * A)`, so `3 * U * q ≤ 3 * X ^ (4 * A) < e ^ (X / 4 - 2)`.
  -- The substitution `W = X ^ 2` turns "for large `W`" into "for large `X = √W`".
  rw [← comap_sqrt_atTop, eventually_comap]
  filter_upwards [eventually_norm_logDeriv_entireL_le_near_one (M := M) (2 * A),
    (tendsto_exp_mul_div_rpow_atTop ↑(4 * A) 4⁻¹ (by simp)).eventually_gt_atTop (.exp 2 * 3),
    eventually_ge_atTop 200, eventually_ge_atTop C, eventually_gt_atTop 0] with
    X h_free h_exp hX200 hXC hX W hW k _ hq U ⟨hWU, hU⟩
  obtain rfl : W = X ^ 2 := by rw [← hW, sq_sqrt (sqrt_pos.1 (hX.trans_eq hW.symm)).le]
  have hU_pos : 0 < U := (pow_pos hX 2).trans_le hWU
  set q : ℕ := M ^ k
  simp only [← pow_mul, rpow_natCast, ← natCast_eq_natCast_iff, Nat.cast_one,
    Set.mem_Icc] at hq hU h_exp ⊢
  have hq_cast : (q : ℝ) ≤ X ^ (2 * A) := by simpa [q] using hq
  by_contra h_none
  have h_le : rexp (4⁻¹ * X) / rexp 2 / q.totient ≤ 3 * U :=
    rexp_div_totient_le_of_no_prime hX200 hWU hC hXC
      (fun hz χ ↦ h_free k χ (1 + _) hq (by simpa))
      (fun p hp h_class hn ↦ h_none ⟨p, hp, h_class, hn⟩)
  have h_large : 3 * U < rexp (4⁻¹ * X) / rexp 2 / q.totient := by
    rw [lt_div_iff₀ (mod_cast Nat.totient_pos.2 (NeZero.pos q)), lt_div_iff₀ (exp_pos 2)]
    calc
      3 * U * q.totient * rexp 2 ≤ 3 * X ^ (2 * A) * X ^ (2 * A) * rexp 2 := by
        grw [Nat.totient_le, hq_cast, hU]
      _ = rexp 2 * 3 * X ^ (4 * A) := by ring
      _ < rexp (4⁻¹ * X) := (lt_div_iff₀ (by positivity)).1 h_exp
  linarith

end AuxiliaryPrimes
