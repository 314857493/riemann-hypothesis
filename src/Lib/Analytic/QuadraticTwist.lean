module

import TauCeti.NumberTheory.ArithmeticFunction.Moebius
import TauCeti.NumberTheory.DirichletCharacter.ArithmeticFunction
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Mollifier
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.Hadamard
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.MeasureTheory.Integral.Bochner.PowerTail
import TauCeti.Analysis.PSeries.Square
import TauCeti.NumberTheory.DirichletCharacter.Conductor
import TauCeti.NumberTheory.DirichletCharacter.Quadratic
import TauCeti.NumberTheory.LSeries.PrimesInAP
import TauCeti.NumberTheory.DirichletCharacter.LFunction.ChangeLevel
public import Lib.Analytic.DirichletTheta
public import TauCeti.NumberTheory.LSeries.Quadratic.ThetaTail.Basic
public import Lib.General.NumberTheory.ImaginaryQuadraticField
import Lib.Analytic.PolyaVinogradov
import Lib.Analytic.ZeroSymmetry
import TauCeti.NumberTheory.LegendreSymbol.JacobiSymbol.OddPart

/-!
# A prime `d` in a class whose quadratic twists have no zero in a box

Fix a class modulo `N` whose primes are `≡ 7` modulo `8` and prime to `N`, and a box
`re s ≥ β = 1/2 + 9 δ`, `|im s| ≤ H`. A prime `d` of the class is bad (`IsBadPrime`) if some
`L(s, ξ (·/d))`, with `ξ` modulo `N`, has a zero in the box. The main estimate is the count
`zero_density_legendreTwist`: there are `O(X ^ (1 - δ))` bad primes up to `X`. Such a count
also follows from the large sieve inequality for real characters; the proof here needs only the
Pólya–Vinogradov inequality, because theta series keep all sums short.

1. For a primitive character `χ ≠ 1` of conductor `q ≤ T²` let `J(χ, T)` be the integral over
   `u ≥ 1 / T` of `|θ_χ(u)| + |θ_{μχ}(u)|` against `du / u`
   (`quadraticTwistGaussianThetaTailIntegral`). If `χ` has parity `j`, the Mellin transform of
   `θ_χ` at `s - 1/2` is `Γ_j L`, and by the functional equation the integral of `|θ_χ(u)| du / u`
   over `u < q ^ (-1/2)` equals that over `u > q ^ (-1/2)`. The truncated transform `𝓜` of
   `θ_{μχ}` (`mollifier`) approximates `Γ_j / L` on `re s = 2`.
2. For large `T` a zero in the box forces `J(χ, T) > T ^ (3 δ)`
   (`eventually_rpow_lt_quadraticTwistGaussianThetaTailIntegral`). Otherwise `Γ_j L 𝓜 - Γ_j²` is
   `≪ T ^ (6 δ)` on `re s = 1/2` and `≪ 1 / T` on `re s = 2`. The right edge has weight `w ≥ 6 δ`
   at the zero, so the interpolated exponent is at most `-(6 δ)²`, while the error there equals
   `-Γ_j²`.
3. In the mean over `v ≤ T²` the theta series with coefficients `αₙ (-v/n°)`, where `n°` is the odd
   part of `n`, are small (`sum_sq_gaussianThetaSeries_jacobiSym_le`): expand the square, bound the
   pairs with `(n n')°` a square trivially and the others by Pólya–Vinogradov. So the sum of the `J`
   is `≪ T ^ (2 + δ)`.
4. By reciprocity `(n/d) = (-d/n°)`, so 2 and 3 give the count, with `T² = N X`, after passing from
   `ξ` to the primitive character that induces it.
5. If all primes of an invertible class were bad, the sum of `log p / p` over the class would
   converge; it diverges, so some prime of the class is not bad
   (`exists_entireL_legendreTwist_ne_zero`).

Notions from Tau Ceti and from other files:
* `gaussianMonomial j` is the weight `w(z) = z ^ j e^(-π z²)` of parity `j`, and `gaussianMellin j`
  is its Mellin transform `Γ_j(s) = ∫_0^∞ w(z) z ^ s dz / z`.
* `gaussianThetaSeries j c u` is `θ_c(u) = u ^ (1/2) ∑_{n ≥ 1} c(n) w(n u)`.
* `quadraticTwistGaussianThetaTailIntegral j c T` is the measure of cancellation
  `J(c, T) = ∫_{1/T}^∞ (|θ_c(u)| + |θ_{μc}(u)|) du / u` of a sequence `c`.
* `χ.legendreTwist d` (Tau Ceti's `DirichletCharacter.legendreTwist`) is the character `χ (·/d)`
  modulo `N d`, for `χ` modulo `N` and a prime `d`.

## Relation to the literature

Known result: zero density for quadratic twists by mean values over real characters. Sources:
Jutila, On mean values of Dirichlet polynomials with real characters, Acta Arith. 27 (1975),
Theorem 2; Heath-Brown, A mean value estimate for real character sums, Acta Arith. 72 (1995). Form
here: a weak density bound for the twists of the characters of a fixed modulus, by a smoothed mean
square of Jacobi symbol sums.
-/

@[expose] public section

open ArithmeticFunction DirichletCharacter Complex Moebius Finset Real ZMod vonMangoldt LSeries
  Filter jacobiSym legendreSym MeasureTheory Nat NumberTheorySymbols
open TauCeti (gaussianMonomial gaussianTheta gaussianThetaSeries gaussianMellin
  quadraticTwistGaussianThetaTailIntegral)

namespace New

variable {N : ℕ} [NeZero N] (j : Fin 2) {δ : ℝ}

section ThreeLines

open Set HadamardThreeLines

/-- The mollifier `𝓜(s) = ∫_{1/T}^∞ θ_{μc}(u) u ^ (s - 1/2) du / u`, where `θ_{μc}` is the theta
series with the coefficients `c(n) μ(n)`. For a character `c = χ` it is the truncated integral for
`Γ_j / L`. -/
noncomputable def mollifier (c : ℕ → ℂ) (T : ℝ) (s : ℂ) : ℂ :=
  ∫ u : ℝ in Ioi T⁻¹, (u : ℂ) ^ (s - 2⁻¹ - 1) • gaussianThetaSeries j (fun n : ℕ ↦ c n * μ n) u

variable {j} {c : ℕ → ℂ} {T : ℝ} {z : ℂ}

/-- For `|c(n)| ≤ 1` and `T > 0` the tail integral `J(c, T)`
(`quadraticTwistGaussianThetaTailIntegral`) is the sum of the tail integrals of `|θ_c(u)| / u` and
`|θ_{μc}(u)| / u`. -/
lemma quadraticTwistGaussianThetaTailIntegral_eq_add (hc : ∀ n : ℕ, ‖c n‖ ≤ 1) (hT : 0 < T) :
    quadraticTwistGaussianThetaTailIntegral j c T =
      (∫ u : ℝ in Ioi T⁻¹, ‖gaussianThetaSeries j c u‖ / u) +
        ∫ u : ℝ in Ioi T⁻¹, ‖gaussianThetaSeries j (fun n : ℕ ↦ c n * μ n) u‖ / u := by
  simp_rw [TauCeti.quadraticTwistGaussianThetaTailIntegral_def, add_div]
  exact integral_add
    (TauCeti.integrableOn_norm_gaussianThetaSeries_div (fun n ↦ hc n) (inv_pos.2 hT))
    (TauCeti.integrableOn_norm_gaussianThetaSeries_div
      (fun n ↦ (ArithmeticFunction.norm_mul_moebius_le n (c n)).trans (hc n)) (inv_pos.2 hT))

lemma integral_norm_gaussianThetaSeries_div_nonneg {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ ∫ u : ℝ in Ioi r, ‖gaussianThetaSeries j c u‖ / u :=
  setIntegral_nonneg measurableSet_Ioi fun _ hu ↦ div_nonneg (norm_nonneg _) (hr.trans hu.out.le)

/-- For `|c(n)| ≤ 1` and `T > 0` the mollifier `𝓜` of `c`, the transform of the theta series of
`c μ` cut to `u > 1 / T`, is holomorphic in `re s > 0` and bounded on `1/2 ≤ re s ≤ 2`. -/
lemma mollifier_differentiableOn_and_bounded (hc : ∀ n : ℕ, ‖c n‖ ≤ 1) (hT : 0 < T) :
    DifferentiableOn ℂ (mollifier j c T) {z : ℂ | 0 < z.re} ∧
    ∃ G : ℝ, ∀ z : ℂ, z.re ∈ Set.Icc 2⁻¹ 2 → ‖mollifier j c T z‖ ≤ G := by
  -- It is the Mellin transform of the series cut to `u > 1 / T`, which is `≪ e^(-u)`.
  let f : ℝ → ℂ := (Ioi T⁻¹).indicator (gaussianTheta j fun n : ℕ ↦ c n * μ n)
  have h_sub : Ioi T⁻¹ ⊆ Ioi 0 := Ioi_subset_Ioi (inv_pos.2 hT).le
  have h_mellin : mollifier j c T = mellin f := by
    ext s
    rw [mellin, ← indicator_smul, setIntegral_indicator measurableSet_Ioi, inter_eq_right.2 h_sub]
    exact setIntegral_congr_fun measurableSet_Ioi fun u hu ↦
      cpow_smul_gaussianThetaSeries s (h_sub hu)
  have hf (u : ℝ) (hu : 0 < u) : ‖f u‖ ≤ 3 * T * rexp (-u) := by
    by_cases h_cut : u ∈ Ioi T⁻¹
    · calc ‖f u‖ ≤ 3 * rexp (-u) / u := by
            simpa only [f, indicator_of_mem h_cut] using
              TauCeti.norm_gaussianTheta_le
                (fun n ↦ (ArithmeticFunction.norm_mul_moebius_le n (c n)).trans (hc n)) hu
        _ ≤ 3 * rexp (-u) / T⁻¹ := by gcongr; exact h_cut.out.le
        _ = 3 * T * rexp (-u) := by field
    · simpa [f, h_cut] using by positivity
  simpa only [h_mellin] using mellin_differentiableOn_and_bounded hf
    (TauCeti.measurable_gaussianTheta.indicator measurableSet_Ioi)

/-- On `re z = 1/2` we have `|∫_r^∞ θ(u) u ^ (z - 1/2) du / u| ≤ ∫_r^∞ |θ(u)| du / u` for `r ≥ 0`,
as `u ^ (z - 1/2)` has modulus `1`; here `θ` is the theta series of `c`. -/
lemma norm_integral_cpow_smul_gaussianThetaSeries_le (hz : z.re = 2⁻¹) {r : ℝ} (hr : 0 ≤ r) :
    ‖∫ u : ℝ in Ioi r, (u : ℂ) ^ (z - 2⁻¹ - 1) • gaussianThetaSeries j c u‖ ≤
      ∫ u : ℝ in Ioi r, ‖gaussianThetaSeries j c u‖ / u := by
  refine (norm_integral_le_integral_norm _).trans_eq
    (setIntegral_congr_fun measurableSet_Ioi fun u (hu : r < u) ↦ ?_)
  simp [norm_cpow_eq_rpow_re_of_pos (hr.trans_lt hu), hz, rpow_neg_one, div_eq_inv_mul]

/-- For `|c(n)| ≤ 1` and `T > 0`, on `re z = 1/2` the mollifier `𝓜` is at most the tail integral
`J(c, T)` in absolute value. -/
lemma norm_mollifier_le (hc : ∀ n : ℕ, ‖c n‖ ≤ 1) (hT : 0 < T) (hz : z.re = 2⁻¹) :
    ‖mollifier j c T z‖ ≤ quadraticTwistGaussianThetaTailIntegral j c T := by
  rw [quadraticTwistGaussianThetaTailIntegral_eq_add hc hT]
  exact le_add_of_nonneg_of_le (integral_norm_gaussianThetaSeries_div_nonneg (inv_pos.2 hT).le)
    (norm_integral_cpow_smul_gaussianThetaSeries_le hz (inv_pos.2 hT).le)

/-- For `|c(n)| ≤ 1`, `re z = 2` and `u > 0`, the trivial bound on the theta series `θ` of `c`
gives `|u ^ (z - 1/2) θ(u) / u| ≤ 3 e^(-u)`. -/
lemma norm_cpow_smul_gaussianThetaSeries_le (hc : ∀ n : ℕ, ‖c n‖ ≤ 1) (hz : z.re = 2) {u : ℝ}
    (hu : 0 < u) :
    ‖(u : ℂ) ^ (z - 2⁻¹ - 1) • gaussianThetaSeries j c u‖ ≤ 3 * rexp (-u) := by
  have h_pow : ‖(u : ℂ) ^ (z - 2⁻¹ - 1)‖ = √u := by
    norm_num [norm_cpow_eq_rpow_re_of_pos hu, sqrt_eq_rpow, hz]
  grw [norm_smul, h_pow, TauCeti.norm_gaussianThetaSeries_le (fun n ↦ hc n) u,
    mul_div_cancel₀ _ (sqrt_pos.2 hu).ne']

variable {q : ℕ} {χ : DirichletCharacter ℂ q}

private lemma mollifier_eq_gaussianMollifier (hT : 0 < T) :
    mollifier j (χ ·) T z = χ.gaussianMollifier j.val T⁻¹ z := by
  rw [mollifier, DirichletCharacter.gaussianMollifier_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
  rw [cpow_smul_gaussianThetaSeries z ((inv_pos.2 hT).trans hu), smul_eq_mul]
  congr 1
  rw [TauCeti.gaussianTheta_def, TauCeti.gaussianDirichletTheta_def,
    ← Equiv.pnatEquivNat.symm.tsum_eq]
  simp [TauCeti.gaussianMonomial_def, Nat.succPNat]

variable [NeZero q]

/-- For a Dirichlet character `χ`, `T > 0` and `re z = 2` we have
`|Γ_j(z) L(z, χ) 𝓜(z) - Γ_j(z)²| ≤ 9 / T`. Here `Γ_j(s) = ∫_0^∞ w(x) x ^ s dx / x` is
`gaussianMellin`, the Mellin transform of the weight `w` of index `j`.
`𝓜(s) = ∫_{1/T}^∞ θ(u) u ^ (s - 1/2) du / u` is `mollifier`, with
`θ(u) = u ^ (1/2) ∑_{n ≥ 1} χ(n) μ(n) w(n u)`; it is the truncation at `1/T` of an integral for
`Γ_j / L`. -/
lemma norm_mul_mollifier_sub_le (hT : 0 < T) (hz : z.re = 2) :
    ‖gaussianMellin j z * χ.LFunction z * mollifier j (χ ·) T z - gaussianMellin j z ^ 2‖ ≤
      9 / T := by
  have hz_one : 1 < z.re := by norm_num [hz]
  have hχ (n : ℕ) : ‖χ n‖ ≤ 1 := χ.norm_le_one n
  -- The difference between `Γ_j / L` and `𝓜` is the integral over `u ≤ 1 / T`.
  have h_tail : ‖mollifier j (χ ·) T z - gaussianMellin j z / χ.LFunction z‖ ≤ 3 * T⁻¹ := by
    have h_inv : χ.LFunction z * LSeries (fun n : ℕ ↦ χ n * μ n) z = 1 := by
      rw [χ.LFunction_eq_LSeries hz_one]
      exact DirichletCharacter.LSeries.mul_mu_eq_one χ hz_one
    have h_factorial : j.val.factorial = 1 := by fin_cases j <;> rfl
    have h_bound := TauCeti.norm_integral_gaussianDirichletTheta_sub j.val
      (fun n _ ↦ χ.norm_mul_moebius_le_one n) (inv_pos.2 hT).le hz
    rw [mollifier_eq_gaussianMollifier hT, DirichletCharacter.gaussianMollifier_def,
      div_eq_mul_inv, mul_comm (gaussianMellin j z)]
    rw [eq_inv_of_mul_eq_one_right h_inv, ← gaussianMellin_eq (zero_lt_one.trans hz_one),
      h_factorial, Nat.cast_one, mul_one, one_mul] at h_bound
    exact h_bound.trans (mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le (inv_pos.2 hT).le)
  -- By Riemann's formula and the trivial bound, `|Γ_j L| ≤ ∫_0^∞ 3 e^(-u) du = 3`.
  have h_prod : ‖gaussianMellin j z * χ.LFunction z‖ ≤ 3 := by
    have h_exp : IntegrableOn (fun u : ℝ ↦ 3 * rexp (-u)) (Ioi 0) :=
      (integrableOn_exp_neg_Ioi 0).const_mul 3
    calc _ = ‖mellin (gaussianThetaSeries j (χ ·)) (z - 2⁻¹)‖ := by
          rw [χ.LFunction_eq_LSeries hz_one, mellin_gaussianThetaSeries hχ hz_one]
      _ ≤ ∫ u : ℝ in Ioi 0, 3 * rexp (-u) := norm_integral_le_of_norm_le h_exp
        (ae_restrict_of_forall_mem measurableSet_Ioi fun _ ↦
          norm_cpow_smul_gaussianThetaSeries_le hχ hz)
      _ = 3 := by rw [integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]
  have hL : χ.LFunction z ≠ 0 :=
    χ.LFunction_ne_zero_of_one_le_re (.inr (ne_of_apply_ne re hz_one.ne')) hz_one.le
  calc _ = ‖gaussianMellin j z * χ.LFunction z *
        (mollifier j (χ ·) T z - gaussianMellin j z / χ.LFunction z)‖ := congrArg norm (by field)
    _ ≤ 3 * (3 * T⁻¹) := by grw [norm_mul, h_prod, h_tail]
    _ = 9 / T := by ring

/-- Let `χ ≠ 1` be primitive of parity `j` and conductor `q ≤ T²`. On `re z = 1/2` we have
`|Γ_j L| ≤ 2 J` for `T > 0`, where `Γ_j` is `gaussianMellin` and `J` is
`quadraticTwistGaussianThetaTailIntegral`: the integral of `|θ_χ(u)| / u` over `u > 0` folds at
`q ^ (-1/2) ≥ 1 / T`. -/
lemma norm_gaussianMellin_mul_LFunction_le (hχ : χ.IsPrimitive) (hχ_ne : χ ≠ 1)
    (h_parity : χ (-1) = (-1) ^ j.val) (hT : 0 < T) (hq : q ≤ T ^ 2) (hz : z.re = 2⁻¹) :
    ‖gaussianMellin j z * χ.LFunction z‖ ≤
      2 * quadraticTwistGaussianThetaTailIntegral j (χ ·) T := by
  have hχ_le (n : ℕ) : ‖χ n‖ ≤ 1 := χ.norm_le_one n
  have h_fix : T⁻¹ ≤ (√q)⁻¹ := inv_anti₀ (by simp [NeZero.pos]) (sqrt_le_iff.2 ⟨hT.le, hq⟩)
  calc ‖gaussianMellin j z * χ.LFunction z‖
    _ ≤ ∫ u : ℝ in Ioi 0, ‖gaussianThetaSeries j (χ ·) u‖ / u := by
      rw [← (hasMellin_gaussianThetaSeries_char hχ_ne h_parity (by norm_num [hz])).2]
      exact norm_integral_cpow_smul_gaussianThetaSeries_le hz le_rfl
    _ = 2 * ∫ u : ℝ in Ioi (√q)⁻¹, ‖gaussianThetaSeries j (χ ·) u‖ / u :=
      integral_norm_gaussianThetaSeries_div hχ_ne h_parity hχ
    _ ≤ 2 * ∫ u : ℝ in Ioi T⁻¹, ‖gaussianThetaSeries j (χ ·) u‖ / u := by
      gcongr
      exacts [ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ div_nonneg (norm_nonneg _)
        ((inv_pos.2 hT).trans hu).le,
        TauCeti.integrableOn_norm_gaussianThetaSeries_div (fun n ↦ hχ_le n) (inv_pos.2 hT)]
    _ ≤ 2 * quadraticTwistGaussianThetaTailIntegral j (χ ·) T := by
      grw [quadraticTwistGaussianThetaTailIntegral_eq_add hχ_le hT,
        ← le_add_of_nonneg_right (integral_norm_gaussianThetaSeries_div_nonneg (inv_pos.2 hT).le)]

variable (j) in
/-- Let `J = quadraticTwistGaussianThetaTailIntegral j (χ ·) T` and let `w` be the fraction of the
way from `re s = 1/2` to `re s = 2`. The mollified error is at most
`C (max 1 J)^(2 (1 - w)) T^(-w)` throughout this strip. The constant depends only on the parity
`j`. -/
theorem norm_mollified_error_le_three_lines :
    ∃ C > (0 : ℝ), ∀ {T : ℝ} {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {s : ℂ},
      χ.IsPrimitive → χ ≠ 1 → χ (-1) = (-1) ^ j.val → 0 < T → q ≤ T ^ 2 →
      s.re ∈ Set.Icc 2⁻¹ 2 →
      let w := (s.re - 2⁻¹) / (2 - 2⁻¹)
      ‖gaussianMellin j s * χ.LFunction s * mollifier j (χ ·) T s - gaussianMellin j s ^ 2‖ ≤
        C * (max 1 (quadraticTwistGaussianThetaTailIntegral j (χ ·) T)) ^ (2 * (1 - w)) *
          T ^ (-w) := by
  obtain ⟨_, G, hG⟩ : DifferentiableOn ℂ (gaussianMellin j) {z : ℂ | 0 < z.re} ∧
      ∃ G : ℝ, ∀ z : ℂ, z.re ∈ Set.Icc 2⁻¹ 2 → ‖gaussianMellin j z‖ ≤ G :=
    gaussianMellin_differentiableOn_and_bdd
  set C : ℝ := 9 + G ^ 2
  have hC : 0 < C := by positivity
  refine ⟨C, hC, fun {T q} _ {χ s} hχ hχ_ne h_parity hT hq hs ↦ ?_⟩
  have hχ_le (n : ℕ) : ‖χ n‖ ≤ 1 := χ.norm_le_one n
  let B := max 1 (quadraticTwistGaussianThetaTailIntegral j (χ ·) T)
  have hB : 1 ≤ B := le_max_left _ _
  have hJ : quadraticTwistGaussianThetaTailIntegral j (χ ·) T ≤ B := le_max_right _ _
  let Ψ (z : ℂ) : ℂ :=
    gaussianMellin j z * χ.LFunction z * mollifier j (χ ·) T z - gaussianMellin j z ^ 2
  have h_left (z : ℂ) (hz : z.re = 2⁻¹) : ‖Ψ z‖ ≤ C * B ^ 2 := by
    have h_prod : ‖gaussianMellin j z * χ.LFunction z‖ ≤ 2 * B :=
      (norm_gaussianMellin_mul_LFunction_le hχ hχ_ne h_parity hT hq hz).trans (by gcongr)
    have h𝓜 : ‖mollifier j (χ ·) T z‖ ≤ B := (norm_mollifier_le hχ_le hT hz).trans hJ
    calc ‖Ψ z‖ ≤ 2 * B * B + G ^ 2 := by
          grw [norm_sub_le, norm_mul, norm_pow, hG z (by norm_num [hz]), h_prod, h𝓜]
      _ ≤ C * B ^ 2 := by
        have hB_sq : 1 ≤ B ^ 2 := one_le_pow₀ hB
        dsimp [C]
        nlinarith only [sq_nonneg B, mul_nonneg (sq_nonneg G) (sub_nonneg.mpr hB_sq)]
  have h_right (z : ℂ) (hz : z.re = 2) : ‖Ψ z‖ ≤ C * T ^ (-1 : ℝ) := by
    grw [norm_mul_mollifier_sub_le hT hz, rpow_neg_one, div_eq_mul_inv,
      show 9 ≤ C from le_add_of_nonneg_right (sq_nonneg G)]
  -- `Γ_j`, `Γ_j L` and `𝓜` are holomorphic and bounded in the strip.
  obtain ⟨_, G₂, hG₂⟩ := mollifier_differentiableOn_and_bounded (j := j) hχ_le hT
  obtain ⟨G₁, hG₁⟩ : ∃ G₁ : ℝ, ∀ z : ℂ,
      z.re ∈ Set.Icc 2⁻¹ 2 → ‖mellin (gaussianTheta j (χ ·)) z‖ ≤ G₁ :=
    (mellin_differentiableOn_and_bounded (fun _ ↦ norm_gaussianTheta_char_le hχ_ne h_parity)
      TauCeti.measurable_gaussianTheta).2
  have h_pos {x : ℝ} (hx : x ∈ Set.Icc 2⁻¹ 2) : 0 < x := lt_of_lt_of_le (by norm_num) hx.1
  have h_diff : DifferentiableOn ℂ Ψ (closure (verticalStrip 2⁻¹ 2)) := by
    have hΨ : DifferentiableOn ℂ Ψ {z : ℂ | 0 < z.re} := by fun_prop
    rw [verticalStrip, closure_preimage_re, closure_Ioo (by norm_num)]
    exact hΨ.mono fun z hz ↦ h_pos hz
  have h_bdd : BddAbove (norm ∘ Ψ '' verticalClosedStrip 2⁻¹ 2) := by
    refine ⟨G₁ * G₂ + G ^ 2, forall_mem_image.2 fun z hz ↦ ?_⟩
    change ‖Ψ z‖ ≤ G₁ * G₂ + G ^ 2
    have hG₁_nonneg : 0 ≤ G₁ := (norm_nonneg _).trans (hG₁ z hz)
    grw [norm_sub_le, norm_mul, norm_pow, ← mellin_gaussianTheta_char hχ_ne h_parity (h_pos hz),
      hG z hz, hG₁ z hz, hG₂ z hz]
  let w : ℝ := (s.re - 2⁻¹) / (2 - 2⁻¹)
  calc ‖Ψ s‖ ≤ (C * B ^ 2) ^ (1 - w) * (C * T ^ (-1 : ℝ)) ^ w :=
        norm_le_interp_of_mem_verticalClosedStrip' (by norm_num) hs
          h_diff.diffContOnCl h_bdd h_left h_right
    _ = C ^ (1 - w + w) * B ^ (2 * (1 - w)) * T ^ (-1 * w) := by
      simp (disch := positivity) only [mul_rpow, rpow_add, rpow_mul, rpow_two]
      ring
    _ = C * B ^ (2 * (1 - w)) * T ^ (-w) := by rw [sub_add_cancel, rpow_one, neg_one_mul]

variable (j) in
/-- For large `T`, a zero of a primitive nonprincipal character with conductor at most `T²`
in `re s ≥ 1/2 + 9δ`, `|im s| ≤ H` forces its theta tail above `T^(3δ)`. At the zero the
mollified error is `-Γ_j(s)²`, whose norm has a positive lower bound on the fixed box. -/
theorem eventually_rpow_lt_quadraticTwistGaussianThetaTailIntegral (hδ : 0 < δ) (H : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {s : ℂ},
      χ.IsPrimitive → χ ≠ 1 → χ (-1) = (-1) ^ j.val → q ≤ T ^ 2 →
      1 / 2 + 9 * δ ≤ s.re → |s.im| ≤ H → χ.LFunction s = 0 →
      T ^ (3 * δ) < quadraticTwistGaussianThetaTailIntegral j (χ ·) T := by
  obtain ⟨C, _, hC⟩ := norm_mollified_error_le_three_lines j
  obtain ⟨c, hc_pos, hc⟩ :
      ∃ c > 0, ∀ s ∈ Set.Icc 2⁻¹ 1 ×ℂ Set.Icc (-H) H, c ≤ ‖gaussianMellin j s‖ :=
    exists_pos_le_norm_gaussianMellin (isCompact_Icc.reProdIm isCompact_Icc)
      fun s hs ↦ lt_of_lt_of_le (by norm_num) (mem_reProdIm.1 hs).1.1
  have h_lim : Tendsto (fun T : ℝ ↦ C * T ^ (-(6 * δ) ^ 2)) atTop (nhds 0) := by
    simpa using (tendsto_rpow_neg_atTop (by positivity : 0 < (6 * δ) ^ 2)).const_mul C
  filter_upwards [h_lim.eventually_lt_const (pow_pos hc_pos 2), eventually_ge_atTop (1 : ℝ)]
    with T h_small hT_one q _ χ s hχ hχ_ne h_parity hq h_re h_im h_zero
  have hT := zero_lt_one.trans_le hT_one
  have h_re_le : s.re ≤ 1 :=
    le_of_not_ge fun hs ↦ χ.LFunction_ne_zero_of_one_le_re (.inl hχ_ne) hs h_zero
  let w := (s.re - 2⁻¹) / (2 - 2⁻¹)
  have hw : 6 * δ ≤ w := (le_div_iff₀ (by norm_num)).2 (by linarith)
  have hw_one : w ≤ 1 := (div_le_iff₀ (by norm_num)).2 (by linarith)
  by_contra! hJ
  have hB : max 1 (quadraticTwistGaussianThetaTailIntegral j (χ ·) T) ≤ T ^ (3 * δ) :=
    max_le (one_le_rpow hT_one (by positivity)) hJ
  -- The left edge carries weight 1 - w. Even at w = 6δ the exponent is -(6δ)².
  have h_exp : 6 * δ * (1 - w) - w ≤ -(6 * δ) ^ 2 := calc
    _ = -(6 * δ) ^ 2 - (1 + 6 * δ) * (w - 6 * δ) := by ring
    _ ≤ _ := sub_le_self _ (mul_nonneg (by positivity) (sub_nonneg.mpr hw))
  apply h_small.not_ge
  calc c ^ 2 ≤ ‖gaussianMellin j s‖ ^ 2 := by grw [hc s ⟨⟨by linarith, h_re_le⟩, abs_le.1 h_im⟩]
    _ ≤ C * (max 1 (quadraticTwistGaussianThetaTailIntegral j (χ ·) T)) ^ (2 * (1 - w)) *
        T ^ (-w) := by
      simpa only [h_zero, mul_zero, zero_mul, zero_sub, norm_neg, norm_pow] using
        hC hχ hχ_ne h_parity hT hq (show s.re ∈ Set.Icc 2⁻¹ 2 from ⟨by linarith, by linarith⟩)
    _ ≤ C * (T ^ (3 * δ)) ^ (2 * (1 - w)) * T ^ (-w) := by gcongr
    _ = C * T ^ (6 * δ * (1 - w) - w) := by
      rw [← rpow_mul hT.le, mul_assoc, ← rpow_add hT]
      congr 2
      ring
    _ ≤ C * T ^ (-(6 * δ) ^ 2) := by gcongr

end ThreeLines

lemma norm_jacobiSym_le_one {R : Type*} [SeminormedRing R] [NormOneClass R] (v : ℤ) (m : ℕ) :
    ‖(J(v | m) : R)‖ ≤ 1 := by
  obtain h | h | h := trichotomy v m <;> simp [h]

lemma norm_mul_jacobiSym_le_one {R : Type*} [SeminormedRing R] [NormOneClass R] {α : ℕ → R}
    (hα : ∀ n : ℕ, ‖α n‖ ≤ 1) (v n : ℕ) :
    ‖α n * J(-v | ordCompl[2] n)‖ ≤ 1 := by
  grw [norm_mul_le, hα, norm_jacobiSym_le_one, mul_one]

/-- For `b ≠ 0` the Jacobi symbol `(·/b)` is a Dirichlet character modulo `b`: it is built by
twisting with one Legendre symbol at a time. -/
lemma exists_dirichletCharacter_eq_jacobiSym (b : ℕ) :
    ∃ ψ : DirichletCharacter ℂ b, b ≠ 0 → ∀ v : ℤ, ψ v = J(v | b) := by
  induction b using induction_on_primes with
  | zero => simp
  | one => exact ⟨1, fun _ v ↦ by simp [Subsingleton.elim (v : ZMod 1) 1]⟩
  | prime_mul p b hp ih =>
    obtain ⟨ψ, hψ⟩ := ih
    have : Fact p.Prime := ⟨hp⟩
    rw [mul_comm p]
    refine ⟨ψ.legendreTwist p, fun hbp v ↦ ?_⟩
    have hb : b ≠ 0 := left_ne_zero_of_mul hbp
    rw [legendreTwist_apply, hψ hb, to_jacobiSym, mul_right' _ hb hp.ne_zero, Int.cast_mul]

/-- If the odd number `m` is not a square, a character modulo `m` whose values are the Jacobi
symbols `(·/m)` is not principal. -/
lemma dirichletCharacter_jacobiSym_ne_one {m : ℕ} (h_odd : Odd m) (h_not_sq : ¬IsSquare m)
    {ψ : DirichletCharacter ℂ m} (hψ : ∀ v : ℤ, ψ v = J(v | m)) : ψ ≠ 1 := by
  have hm : m ≠ 0 := h_odd.pos.ne'
  have : NeZero m := ⟨hm⟩
  rintro rfl
  -- Write `m = c² a` with `a` squarefree. As `a ≠ 1`, it has a prime factor `p`, which is odd.
  obtain ⟨a, c, -, -, rfl, ha⟩ := Nat.sq_mul_squarefree_of_pos h_odd.pos
  have ha_ne : a ≠ 1 := fun h_eq ↦ h_not_sq ⟨c, by rw [h_eq, mul_one, sq]⟩
  obtain ⟨p, hp, b, rfl⟩ : ∃ p : ℕ, p.Prime ∧ p ∣ a := exists_prime_and_dvd ha_ne
  have : Fact p.Prime := ⟨hp⟩
  have hp_two : p ≠ 2 := h_odd.of_mul_right.of_mul_left.ne_two_of_dvd_nat dvd_rfl
  have h_coprime : b.Coprime p := (coprime_of_squarefree_mul ha).symm
  obtain ⟨hc, -, hb⟩ : c ≠ 0 ∧ p ≠ 0 ∧ b ≠ 0 := by simpa using hm
  obtain ⟨ψb, hψb⟩ := exists_dirichletCharacter_eq_jacobiSym b
  -- On units mod `m` we have `(u/c)² = 1`, so the twist of `(·/b)` by `p` would be principal.
  have h_dvd : b * p ∣ c ^ 2 * (p * b) := by simp [mul_comm]
  refine legendreTwist_ne_one ψb p hp_two h_coprime ?_
  refine (changeLevel_eq_one_iff h_dvd).1 (MulChar.ext fun u ↦ ?_)
  let v : ℤ := u.val.cast
  have h_symbol : J(v | c) ^ 2 * (J(v | p) * J(v | b)) = 1 := by
    have h_unit : (J(v | c ^ 2 * (p * b)) : ℂ) = 1 := by simp [← hψ, v]
    rw [mul_right' _ (by simpa) (by simp [hb, hp.ne_zero]), mul_right' _ hp.ne_zero hb,
      jacobiSym.pow_right] at h_unit
    exact_mod_cast h_unit
  have h_sq : J(v | c) ^ 2 = 1 := by
    obtain h_c | h_c | h_c := trichotomy v c <;> simp [h_c] at h_symbol ⊢
  have h_twist : ψb.legendreTwist p v = 1 := by
    rw [h_sq, one_mul, mul_comm] at h_symbol
    rw [legendreTwist_apply, hψb hb, to_jacobiSym]
    exact_mod_cast h_symbol
  rwa [changeLevel_eq_cast_of_dvd, ← intCast_cast, MulChar.one_apply_coe]

/-- If the odd number `m` is not a square, the symbol `(·/m)` is a non-principal character, so the
Pólya–Vinogradov inequality gives `|∑_{v ≤ X} (-v/m)| ≤ 2 √m (1 + log m)`. -/
lemma norm_sum_jacobiSym_le {m : ℕ} (h_odd : Odd m) (h_not_sq : ¬IsSquare m) (X : ℕ) :
    ‖∑ v ∈ Ioc 0 X, (J(-v | m) : ℂ)‖ ≤ 2 * √m * (1 + Real.log m) := by
  have hm : m ≠ 0 := h_odd.pos.ne'
  have : NeZero m := ⟨hm⟩
  obtain ⟨ψ, hψ⟩ := exists_dirichletCharacter_eq_jacobiSym m
  -- We have `(-v/m) = (-1/m) (v/m)`, so a sign comes out of the sum.
  have h_neg (v : ℕ) : (J(-v | m) : ℂ) = ψ (-1) * ψ v := by simp [← hψ hm, ← map_mul]
  calc _ = ‖ψ (-1)‖ * ‖∑ v ∈ Ioc 0 X, ψ v‖ := by simp_rw [h_neg, ← mul_sum, norm_mul]
    _ ≤ 2 * √m * (1 + Real.log m) := by
      grw [ψ.norm_le_one, one_mul,
        polya_vinogradov (dirichletCharacter_jacobiSym_ne_one h_odd h_not_sq (hψ hm)) X]

/-- If the odd part `n°` of `n` is not a square, then, for `δ > 0`, the sums of `(-v/n°)` over
`v ≤ X` are at most `2 (1 + 2 / δ) n ^ (1/2 + δ/2)` in absolute value. -/
lemma norm_sum_jacobiSym_ordCompl_le (hδ : 0 < δ) {n : ℕ}
    (h_not_sq : ¬IsSquare (ordCompl[2] n)) (X : ℕ) :
    ‖∑ v ∈ Ioc 0 X, (J(-v | ordCompl[2] n) : ℂ)‖ ≤ 2 * (1 + 2 / δ) * (n : ℝ) ^ (1 / 2 + δ / 2) := by
  have hn : n ≠ 0 := by
    intro h_zero
    simp [h_zero] at h_not_sq
  have hn_pos : (0 : ℝ) < n := by positivity
  have h_odd : _root_.Odd (ordCompl[2] n) := coprime_two_left.1 (coprime_ordCompl prime_two hn)
  have h_log : 1 + Real.log n ≤ (1 + 2 / δ) * (n : ℝ) ^ (δ / 2) := by
    have h_one : 1 ≤ (n : ℝ) ^ (δ / 2) := one_le_rpow (mod_cast hn.bot_lt) (half_pos hδ).le
    have h_le : Real.log n ≤ (n : ℝ) ^ (δ / 2) / (δ / 2) := log_le_rpow_div hn_pos.le (half_pos hδ)
    exact (add_le_add h_one h_le).trans_eq (by field)
  have h_pos : 0 < ordCompl[2] n := h_odd.pos
  have h_le : ordCompl[2] n ≤ n := ordCompl_le n 2
  calc _ ≤ 2 * √n * (1 + Real.log n) := (norm_sum_jacobiSym_le h_odd h_not_sq X).trans (by gcongr)
    _ ≤ 2 * √n * ((1 + 2 / δ) * (n : ℝ) ^ (δ / 2)) := by grw [h_log]
    _ = _ := by rw [rpow_add hn_pos, sqrt_eq_rpow]; ring

/-- For every `A > 0` the weight `w(x) = x ^ j e^(-π x²)` (`gaussianMonomial`) is `≪_A x ^ (-A)`
for `x > 0`. -/
lemma exists_abs_gaussianMonomial_le_rpow {A : ℝ} (hA : 0 < A) :
    ∃ C > (0 : ℝ), ∀ x > (0 : ℝ), |gaussianMonomial j x| ≤ C * x ^ (-A) := by
  refine ⟨3 * A ^ A, by positivity, fun x hx ↦ (norm_gaussianMonomial_le hx.le).trans ?_⟩
  -- At scale `x / A`, the linear bound `x / A ≤ exp (x / A)` gives the inverse-power bound.
  have h_decay : rexp (-x) ≤ (A / x) ^ A := by
    rw [TauCeti.exp_neg_le_rpow_iff (by positivity) hA, Real.exp_neg, ← inv_div x A]
    exact inv_anti₀ (div_pos hx hA) (by linarith [Real.add_one_le_exp (x / A)])
  calc 3 * rexp (-x) ^ 2 ≤ 3 * (A / x) ^ A := by
        grw [pow_le_of_le_one (exp_nonneg _) (by simp [hx.le]) two_ne_zero, h_decay]
    _ = _ := by rw [div_rpow hA.le hx.le, rpow_neg hx.le, div_eq_mul_inv, mul_assoc]

/-- For `A > 0`, `u > 0` and positive integers `n`, `m` we have
`u |w(n u)| |w(m u)| ≪_A u ^ (1 - 2 A) (n m) ^ (-A)`, with `w = gaussianMonomial j` the weight
`x ^ j e^(-π x²)`. -/
lemma exists_mul_abs_gaussianMonomial_mul_le {A : ℝ} (hA : 0 < A) :
    ∃ C > (0 : ℝ), ∀ u > (0 : ℝ), ∀ n m : ℕ+,
      u * |gaussianMonomial j (n * u)| * |gaussianMonomial j (m * u)| ≤
        C * u ^ (1 - 2 * A) * (n * m : ℝ) ^ (-A) := by
  obtain ⟨C, _, hC⟩ := exists_abs_gaussianMonomial_le_rpow j hA
  refine ⟨C ^ 2, by positivity, fun u hu n m ↦ ?_⟩
  calc u * |gaussianMonomial j (n * u)| * |gaussianMonomial j (m * u)|
    _ ≤ u * (C * (n * u) ^ (-A)) * (C * (m * u) ^ (-A)) := by
      grw [hC _ (by positivity), hC _ (by positivity)]
    _ = C ^ 2 * u ^ (1 - 2 * A) * (n * m : ℝ) ^ (-A) := by
      simp (disch := positivity) only [show 1 - 2 * A = 1 + -A + -A by ring, rpow_add, rpow_one,
        mul_rpow]
      ring

/-- For `σ > 1/2`, the terms `(n m) ^ (-σ)` of the pairs `(n, m)` of positive integers for which
the odd part `ordCompl[2] (n m)` is a square, that is `n m = l²` or `2 l²`, have a nonnegative
summable majorant. -/
lemma exists_summable_ge_of_isSquare_ordCompl {σ : ℝ} (hσ : 1 / 2 < σ) :
    ∃ W : ℕ+ × ℕ+ → ℝ, Summable W ∧ (∀ p : ℕ+ × ℕ+, 0 ≤ W p) ∧
      ∀ n m : ℕ+, IsSquare (ordCompl[2] (n * m : ℕ)) → (n * m : ℝ) ^ (-σ) ≤ W (n, m) := by
  let toNatPair := Prod.map PNat.val PNat.val
  let squarePairs : Set (ℕ × ℕ) := {q | IsSquare (ordCompl[2] (q.1 * q.2))}
  let weight := squarePairs.indicator (fun q ↦ ((q.1 : ℝ) * q.2) ^ (-σ))
  have h_inj : Function.Injective toNatPair :=
    PNat.coe_injective.prodMap PNat.coe_injective
  have h_sum : Summable weight := Nat.summable_rpow_isSquare_ordCompl 2 (by linarith)
  refine ⟨weight ∘ toNatPair, h_sum.comp_injective h_inj, ?_, ?_⟩
  · intro p
    exact Set.indicator_nonneg (fun _ _ ↦ Real.rpow_nonneg (by positivity) _) _
  · intro n m h_square
    have h_mem : toNatPair (n, m) ∈ squarePairs := h_square
    change _ ≤ weight (toNatPair (n, m))
    dsimp only [weight]
    rw [Set.indicator_of_mem h_mem]
    exact le_rfl

/-- Let `w = gaussianMonomial j` be the weight `z ^ j e^(-π z²)` and `n°` the odd part of `n`. For
`δ > 0` there is a summable `M`, depending only on `δ` and `j`, such that for `T > 0` and
`u ≥ 1 / T` we have `u |w(n u)| |w(m u)| |∑_{v ≤ T²} (-v/(n m)°)| ≤ M (n, m) T² u ^ (-2 δ)`. This
bounds the term of the pair `(n, m)` in the expanded mean square. -/
lemma exists_summable_mul_norm_sum_jacobiSym_le (j : Fin 2) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℕ+ × ℕ+ → ℝ, Summable M ∧ ∀ T > (0 : ℝ), ∀ u ≥ T⁻¹, ∀ n m : ℕ+,
      u * |gaussianMonomial j (n * u)| * |gaussianMonomial j (m * u)| *
          ‖∑ v ∈ Ioc 0 ⌊T ^ 2⌋₊, (J(-v | ordCompl[2] (n * m : ℕ)) : ℂ)‖ ≤
        M (n, m) * (T ^ 2 * u ^ (-2 * δ)) := by
  obtain ⟨C₁, _, hC₁⟩ :=
    exists_mul_abs_gaussianMonomial_mul_le j (A := 1 / 2 + δ) (by positivity)
  obtain ⟨C₂, _, hC₂⟩ :=
    exists_mul_abs_gaussianMonomial_mul_le j (A := 3 / 2 + δ) (by positivity)
  obtain ⟨W, hW, hW_nonneg, hW_ge⟩ :=
    exists_summable_ge_of_isSquare_ordCompl (σ := 1 / 2 + δ) (by linarith)
  have h_zeta : Summable fun n : ℕ+ ↦ ‖(n : ℝ) ^ (-1 - δ / 2)‖ :=
    (summable_pnat_iff_summable_nat (f := fun n : ℕ ↦ ‖(n : ℝ) ^ (-1 - δ / 2)‖)).2
      (summable_nat_rpow.2 (by linarith)).norm
  let C₃ : ℝ := C₂ * (2 * (1 + 2 / δ))
  refine ⟨fun p ↦ C₁ * W p + C₃ * ((p.1 : ℝ) ^ (-1 - δ / 2) * (p.2 : ℝ) ^ (-1 - δ / 2)),
    (hW.mul_left C₁).add ((summable_mul_of_summable_norm h_zeta h_zeta).mul_left C₃),
    fun T hT u hu n m ↦ ?_⟩
  have hu_pos : 0 < u := (inv_pos.2 hT).trans_le hu
  have hW_pair : 0 ≤ W (n, m) := hW_nonneg _
  by_cases h_sq : IsSquare (ordCompl[2] (n * m : ℕ))
  · -- The sum over `v` is at most `T²`.
    have h_triv : ‖∑ v ∈ Ioc 0 ⌊T ^ 2⌋₊, (J(-v | ordCompl[2] (n * m : ℕ)) : ℂ)‖ ≤ T ^ 2 := by
      grw [norm_sum_le_of_le _ fun _ _ ↦ norm_jacobiSym_le_one _ _]
      simpa using floor_le (sq_nonneg T)
    calc _
      _ ≤ C₁ * u ^ (1 - 2 * (1 / 2 + δ)) * W (n, m) * T ^ 2 := by
        grw [hC₁ u hu_pos n m, hW_ge n m h_sq, h_triv]
      _ = C₁ * W (n, m) * (T ^ 2 * u ^ (-2 * δ)) := by ring_nf
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  · -- Pólya–Vinogradov bounds the sum over `v`, and the spare factor `u⁻²` is at most `T²`.
    have hu_sq : u ^ (-2 : ℝ) ≤ T ^ 2 := by
      grw [rpow_neg hu_pos.le, rpow_two, ← hu.le, inv_pow, inv_inv]
    calc _
      _ ≤ C₂ * u ^ (1 - 2 * (3 / 2 + δ)) * (n * m : ℝ) ^ (-(3 / 2 + δ)) *
          (2 * (1 + 2 / δ) * (n * m : ℝ) ^ (1 / 2 + δ / 2)) := by
        grw [hC₂ u hu_pos n m, norm_sum_jacobiSym_ordCompl_le hδ h_sq, Nat.cast_mul]
      _ = C₃ * ((n * m : ℝ) ^ (-(3 / 2 + δ)) * (n * m : ℝ) ^ (1 / 2 + δ / 2)) *
          (u ^ (-2 : ℝ) * u ^ (-2 * δ)) := by
        rw [← rpow_add hu_pos, show -2 + -2 * δ = 1 - 2 * (3 / 2 + δ) by ring]
        ring
      _ ≤ C₃ * ((n : ℝ) ^ (-1 - δ / 2) * (m : ℝ) ^ (-1 - δ / 2)) * (T ^ 2 * u ^ (-2 * δ)) := by
        grw [hu_sq, ← rpow_add (by positivity), show -(3 / 2 + δ) + (1 / 2 + δ / 2) = -1 - δ / 2
          by ring, mul_rpow (by positivity) (by positivity)]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)

/-- **Mean value.** Let `n°` be the odd part of `n`, `w(z) = z ^ j e^(-π z²)` and `δ > 0`. For
`T > 0`, `u ≥ 1 / T` and `|αₙ| ≤ 1`, the theta series `θ_v(u) = u ^ (1/2) ∑ₙ αₙ (-v/n°) w(n u)`
(`gaussianThetaSeries`) satisfy `∑_{1 ≤ v ≤ T²} |θ_v(u)|² ≪_δ T² u ^ (-2 δ)`. This is a form of
an estimate of Elliott.

It replaces Heath-Brown's quadratic large sieve: here the coefficients are bounded by `1`, the
weight is fixed, and the effective length `1 / u` of the sums is at most `T`, the square root of the
range of `v`. -/
theorem sum_sq_gaussianThetaSeries_jacobiSym_le (j : Fin 2) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ T > (0 : ℝ), ∀ u ≥ T⁻¹, ∀ α : ℕ → ℂ, (∀ n : ℕ, ‖α n‖ ≤ 1) →
      ∑ v ∈ Ioc 0 ⌊T ^ 2⌋₊,
          ‖gaussianThetaSeries j (fun n : ℕ ↦ α n * J(-v | ordCompl[2] n)) u‖ ^ 2 ≤
        C * (T ^ 2 * u ^ (-2 * δ)) := by
  -- Expand the square into a sum over pairs `(n, m)` with the inner sum `∑_v (-v / (n m)°)`.
  obtain ⟨M, hM, hM_ge⟩ := exists_summable_mul_norm_sum_jacobiSym_le j hδ
  refine ⟨∑' p, M p, fun T hT u hu α hα ↦ ?_⟩
  have hu_pos : 0 < u := (inv_pos.2 hT).trans_le hu
  let a (v : ℕ) (n : ℕ+) : ℂ := √u * (α n * J(-v | ordCompl[2] n) * gaussianMonomial j (n * u))
  let θ (v : ℕ) : ℂ := gaussianThetaSeries j (fun n : ℕ ↦ α n * J(-v | ordCompl[2] n)) u
  have ha (v : ℕ) : HasSum (a v) (θ v) := by
    simpa only [θ, TauCeti.gaussianThetaSeries_def, TauCeti.gaussianTheta_def] using
      (TauCeti.summable_gaussianTheta (j := j) (c := fun n : ℕ ↦ α n * J(-v | ordCompl[2] n))
        (fun n ↦ norm_mul_jacobiSym_le_one hα v n) hu_pos).hasSum.mul_left (√u : ℂ)
  have h_expand : HasSum (fun p : ℕ+ × ℕ+ ↦ ∑ v ∈ Ioc 0 ⌊T ^ 2⌋₊, a v p.1 * star (a v p.2))
      (∑ v ∈ Ioc 0 ⌊T ^ 2⌋₊, θ v * star (θ v)) :=
    hasSum_sum fun v _ ↦ (ha v).mul (g := star (a v)) (ha v).star
      (summable_mul_of_summable_norm (ha v).summable.norm (ha v).summable.star.norm)
  have h_pair (n m : ℕ+) (v : ℕ) : a v n * star (a v m) =
      α n * star (α m) * (u * gaussianMonomial j (n * u) * gaussianMonomial j (m * u) : ℝ) *
        J(-v | ordCompl[2] (n * m : ℕ)) := by
    have h_sqrt : (√u : ℂ) * √u = u := mod_cast mul_self_sqrt hu_pos.le
    rw [ordCompl_mul, mul_right' _ (ordCompl_pos 2 n.ne_zero).ne' (ordCompl_pos 2 m.ne_zero).ne']
    simp only [a, star_mul', star_intCast, star_def, conj_ofReal, ofReal_mul, Int.cast_mul]
    linear_combination α n * (starRingEnd ℂ) (α m) * gaussianMonomial j (n * u) *
      gaussianMonomial j (m * u) * J(-v | ordCompl[2] n) * J(-v | ordCompl[2] m) * h_sqrt
  calc ∑ v ∈ Ioc 0 ⌊T ^ 2⌋₊, ‖θ v‖ ^ 2
    _ ≤ ‖∑ v ∈ Ioc 0 ⌊T ^ 2⌋₊, θ v * star (θ v)‖ := by
      simp_rw [star_def, mul_conj']
      exact mod_cast le_norm_self _
    _ ≤ _ := h_expand.norm_le_of_bounded (hM.hasSum.mul_right _) fun (n, m) ↦ by
      calc ‖∑ v ∈ Ioc 0 ⌊T ^ 2⌋₊, a v n * star (a v m)‖
        _ = ‖α n‖ * ‖α m‖ * (u * |gaussianMonomial j (n * u)| * |gaussianMonomial j (m * u)|) *
            ‖∑ v ∈ Ioc 0 ⌊T ^ 2⌋₊, (J(-v | ordCompl[2] (n * m : ℕ)) : ℂ)‖ := by
          rw [sum_congr rfl fun v _ ↦ h_pair n m v, ← mul_sum]
          simp [abs_of_pos hu_pos]
        _ ≤ M (n, m) * (T ^ 2 * u ^ (-2 * δ)) := by
          grw [hα, hα, one_mul, one_mul, hM_ge T hT u hu n m]

/-- For `|αₙ| ≤ 1` let `θ_v(u) = u ^ (1/2) ∑_{n ≥ 1} αₙ (-v/n°) w(n u)` be the
`gaussianThetaSeries` with the weight `w` of index `j`. Here `(-v/n°)` is the Jacobi symbol and `n°`
is the odd part of `n`. For `δ > 0` there is a `C` such that for all `T > 0` and all such `α` we
have `∑_{0 < v ≤ T²} ∫_{1/T}^∞ |θ_v(u)| du / u ≤ C T ^ (2 + δ)`, the sum being over all `v`, prime
or not: by Cauchy–Schwarz and the mean value estimate, `∑_{v ≤ T²} |θ_v(u)| ≪ T² u ^ (-δ)` for
`u ≥ 1 / T`. -/
lemma sum_integral_norm_gaussianThetaSeries_div_le (j : Fin 2) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ T > (0 : ℝ), ∀ α : ℕ → ℂ, (∀ n : ℕ, ‖α n‖ ≤ 1) →
      ∑ v ∈ Ioc 0 ⌊T ^ 2⌋₊,
          ∫ u : ℝ in Set.Ioi T⁻¹,
            ‖gaussianThetaSeries j (fun n : ℕ ↦ α n * J(-v | ordCompl[2] n)) u‖ / u ≤
        C * T ^ (2 + δ) := by
  obtain ⟨C, hC⟩ := sum_sq_gaussianThetaSeries_jacobiSym_le j hδ
  refine ⟨√C / δ, fun T hT α hα ↦ ?_⟩
  let θ (v : ℕ) : ℝ → ℂ := gaussianThetaSeries j fun n : ℕ ↦ α n * J(-v | ordCompl[2] n)
  have h_bound : ∀ᵐ u ∂volume.restrict (Set.Ioi T⁻¹),
      ∑ v ∈ Ioc 0 ⌊T ^ 2⌋₊, ‖θ v u‖ ^ 2 ≤ (C * T ^ 2) * u ^ (-2 * δ) :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ by
      simpa only [θ, mul_assoc] using hC T hT u hu.le α hα
  have h_card : √(↑(#(Ioc 0 ⌊T ^ 2⌋₊)) : ℝ) ≤ T := by
    rw [Nat.card_Ioc, Nat.sub_zero]
    exact (sqrt_le_sqrt (floor_le (sq_nonneg T))).trans_eq (sqrt_sq hT.le)
  calc ∑ v ∈ Ioc 0 ⌊T ^ 2⌋₊, ∫ u : ℝ in Set.Ioi T⁻¹, ‖θ v u‖ / u
      ≤ √(↑(#(Ioc 0 ⌊T ^ 2⌋₊)) : ℝ) * √(C * T ^ 2) * (T⁻¹) ^ (-δ) / δ :=
        MeasureTheory.sum_setIntegral_norm_div_le_of_sum_sq_le (inv_pos.2 hT) hδ h_bound
    _ ≤ T * √(C * T ^ 2) * (T⁻¹) ^ (-δ) / δ := by gcongr
    _ = √C / δ * T ^ (2 + δ) := by
      rw [sqrt_mul' _ (sq_nonneg T), sqrt_sq hT.le, inv_rpow hT.le, rpow_neg hT.le, inv_inv,
        rpow_add hT, rpow_two]
      ring

/-- For `δ, T > 0` and `|αₙ| ≤ 1`, the sum over `v ≤ T²` of
`quadraticTwistGaussianThetaTailIntegral` (the integral over `u > 1 / T` of `|θ_c(u)| + |θ_{μc}(u)|`
against `du / u`) for the coefficients `cₙ = αₙ (-v/n°)` is `≪_δ T ^ (2 + δ)`, where `n°` is the odd
part of `n`. -/
lemma sum_quadraticTwistGaussianThetaTailIntegral_le (j : Fin 2) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ T > (0 : ℝ), ∀ α : ℕ → ℂ, (∀ n : ℕ, ‖α n‖ ≤ 1) →
      ∑ v ∈ Ioc 0 ⌊T ^ 2⌋₊,
          quadraticTwistGaussianThetaTailIntegral j (fun n : ℕ ↦ α n * J(-v | ordCompl[2] n)) T ≤
        C * T ^ (2 + δ) := by
  obtain ⟨C, hC⟩ := sum_integral_norm_gaussianThetaSeries_div_le j hδ
  refine ⟨C + C, fun T hT α hα ↦ ?_⟩
  -- The coefficients of `θ_{μc}` are those of `θ_c` with `α` replaced by `α μ`.
  simp_rw [quadraticTwistGaussianThetaTailIntegral_eq_add (norm_mul_jacobiSym_le_one hα _) hT,
    mul_right_comm (α _), sum_add_distrib, add_mul]
  exact add_le_add (hC T hT α hα)
    (hC T hT _ fun n ↦ (ArithmeticFunction.norm_mul_moebius_le n (α n)).trans (hα n))

/-- The twist `χ.legendreTwist d` of a character `χ` mod `M` by the Legendre symbol of a prime `d`
is the product of `χ` and the Legendre character mod `d`, both changed to the level `M * d`. -/
lemma legendreTwist_eq_mul {M d : ℕ} [Fact d.Prime] (χ : DirichletCharacter ℂ M) :
    χ.legendreTwist d = χ.changeLevel (dvd_mul_right M d) *
      changeLevel (dvd_mul_left d M) ((chiK d).ringHomComp (algebraMap ℤ ℂ)) := by
  refine MulChar.ext fun u ↦ ?_
  obtain ⟨n, hn⟩ := ZMod.intCast_surjective (u : ZMod (M * d))
  have h_cop : IsCoprime n (M * d : ℕ) :=
    ((ZMod.isUnit_intCast_iff_isCoprime n (M * d)).1 (hn ▸ u.isUnit)).symm
  rw [← hn, legendreTwist_apply, MulChar.mul_apply, changeLevel_eq_cast_of_dvd' _ _ h_cop,
    changeLevel_eq_cast_of_dvd' _ _ h_cop]
  rfl

/-- Twisting by the Legendre character of an odd prime coprime to the conductor multiplies the
conductor by that prime. -/
lemma conductor_legendreTwist {N : ℕ} (χ : DirichletCharacter ℂ N) (d : ℕ) [Fact d.Prime]
    (hd : d ≠ 2) (hχ : χ.conductor.Coprime d) :
    (χ.legendreTwist d).conductor = χ.conductor * d := by
  obtain rfl | hN := eq_zero_or_neZero N
  · simp [conductor_eq_zero_iff_level_eq_zero.mpr]
  have hε : (changeLevel (dvd_mul_left d N)
      ((chiK d).ringHomComp (algebraMap ℤ ℂ))).conductor = d :=
    conductor_changeLevel_quadraticChar (by norm_num) hd _
  rw [legendreTwist_eq_mul, conductor_mul_of_coprime, conductor_changeLevel, hε]
  simpa only [conductor_changeLevel χ, hε] using hχ

/-- The twist `ψ.legendreTwist d` of a primitive character `ψ` mod `M` by the Legendre symbol of an
odd prime `d` that does not divide `M` is primitive. -/
lemma isPrimitive_legendreTwist {M d : ℕ} [Fact d.Prime] {ψ : DirichletCharacter ℂ M}
    (hψ : ψ.IsPrimitive) (h2 : d ≠ 2) (hM : M.Coprime d) : (ψ.legendreTwist d).IsPrimitive := by
  change (ψ.legendreTwist d).conductor = M * d
  rw [conductor_legendreTwist ψ d h2 (hM.of_dvd_left ψ.conductor_dvd_level), hψ]

/-- The number `d` is a prime, and the `L`-function of the twist `ψ (·/d)` (`ψ.legendreTwist d`) has
a zero in the box `re s ≥ β`, `|im s| ≤ H`. -/
structure IsPrimeWithTwistZero (ψ : DirichletCharacter ℂ N) (β H : ℝ) (d : ℕ) : Prop where
  /-- The number `d` is prime. -/
  [prime : Fact d.Prime]
  /-- The function `L(s, ψ (·/d))` vanishes at a point of the box. -/
  exists_zero : ∃ s : ℂ, β ≤ s.re ∧ |s.im| ≤ H ∧ (ψ.legendreTwist d).LFunction s = 0

open scoped Classical in
/-- Let `ψ` be primitive modulo `M`, `δ > 0` and `H` real. Then only `O(T ^ (2 - 2 δ))` primes
`d ≡ 7 mod 8` with `M d ≤ T²` and prime to `M` have a twist `ψ (·/d)` whose `L`-function has a zero
in the box `re s ≥ 1/2 + 9 δ`, `|im s| ≤ H` (`IsPrimeWithTwistZero`): each has
`quadraticTwistGaussianThetaTailIntegral > T ^ (3 δ)`, and the sum of these integrals is
`≪ T ^ (2 + δ)`. -/
lemma exists_card_zero_legendreTwist_le {δ : ℝ} (hδ : 0 < δ) (H : ℝ) {M : ℕ} [NeZero M]
    {ψ : DirichletCharacter ℂ M} (hψ : ψ.IsPrimitive) :
    ∃ C : ℝ, ∀ᶠ T : ℝ in atTop,
      #{d ∈ Ioc 0 ⌊T ^ 2⌋₊ | d % 8 = 7 ∧ M.Coprime d ∧ M * d ≤ T ^ 2 ∧
        IsPrimeWithTwistZero ψ (1 / 2 + 9 * δ) H d} ≤ C * T ^ (2 - 2 * δ) := by
  -- The parity `j` of the twists does not depend on `d`: it is opposite to that of `ψ`.
  obtain ⟨j, hj⟩ : ∃ j : Fin 2, ψ (-1) = -(-1) ^ j.val := ψ.even_or_odd.elim
    (fun h ↦ ⟨1, h.trans (by norm_num)⟩) fun h ↦ ⟨0, h.trans (by norm_num)⟩
  obtain ⟨C, hC⟩ := sum_quadraticTwistGaussianThetaTailIntegral_le j hδ
  refine ⟨C, ?_⟩
  filter_upwards [eventually_rpow_lt_quadraticTwistGaussianThetaTailIntegral j hδ H,
    eventually_gt_atTop 0] with T h_lines hT
  let F (v : ℕ) : ℝ :=
    quadraticTwistGaussianThetaTailIntegral j (fun n : ℕ ↦ ψ n * J(-v | ordCompl[2] n)) T
  have h_large (d : ℕ) (h8 : d % 8 = 7) (hM : M.Coprime d) (hd : M * d ≤ T ^ 2)
      (h_twist : IsPrimeWithTwistZero ψ (1 / 2 + 9 * δ) H d) : T ^ (3 * δ) < F d := by
    have : Fact d.Prime := h_twist.prime
    obtain ⟨s, h_re, h_im, h_zero⟩ := h_twist.exists_zero
    have h_par : ψ.legendreTwist d (-1) = (-1) ^ j.val := by
      simpa [hj, legendreSym.at_neg_one (show d ≠ 2 by omega),
        χ₄_nat_three_mod_four (show d % 4 = 3 by omega)] using legendreTwist_apply ψ d (-1)
    have h_coeff (n : ℕ+) : ψ.legendreTwist d n = ψ n * J(-d | ordCompl[2] (n : ℕ)) := by
      simp [legendreSym.to_jacobiSym,
        TauCeti.jacobiSym_eq_jacobiSym_neg_ordCompl_two h8 n.ne_zero]
    simpa only [F, TauCeti.quadraticTwistGaussianThetaTailIntegral_def,
      TauCeti.gaussianThetaSeries_def, TauCeti.gaussianTheta_def, h_coeff] using
      h_lines (isPrimitive_legendreTwist hψ (by omega) hM) (legendreTwist_ne_one ψ d (by omega) hM)
        h_par (mod_cast hd) h_re h_im h_zero
  have hF (v : ℕ) : 0 ≤ F v := TauCeti.quadraticTwistGaussianThetaTailIntegral_nonneg T
  -- The number of these primes times `T ^ (3 δ)` is at most `∑ F v`.
  refine le_of_mul_le_mul_right ?_ (rpow_pos_of_pos hT (3 * δ))
  let S : Finset ℕ := {d ∈ Ioc 0 ⌊T ^ 2⌋₊ | d % 8 = 7 ∧ M.Coprime d ∧ M * d ≤ T ^ 2 ∧
    IsPrimeWithTwistZero ψ (1 / 2 + 9 * δ) H d}
  calc #S * T ^ (3 * δ)
    _ ≤ ∑ d ∈ S, F d := by
      simpa using card_nsmul_le_sum S F _ fun d hd_mem ↦
        have ⟨_, h8, hM, hd, h_twist⟩ := mem_filter.1 hd_mem
        (h_large d h8 hM hd h_twist).le
    _ ≤ ∑ v ∈ Ioc 0 ⌊T ^ 2⌋₊, F v :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun v _ _ ↦ hF v
    _ ≤ C * T ^ (2 + δ) := hC T hT _ fun n ↦ ψ.norm_le_one n
    _ = C * T ^ (2 - 2 * δ) * T ^ (3 * δ) := by
      rw [mul_assoc, ← rpow_add hT]
      ring_nf

/-- A prime `d` of the class `a` modulo `N` is bad if some `L(s, ξ (·/d))`, with `ξ` modulo `N`, has
a zero in the box `re s ≥ β`, `|im s| ≤ H`. -/
def IsBadPrime (a : ZMod N) (β H : ℝ) (d : ℕ) : Prop :=
  (d : ZMod N) = a ∧ ∃ ξ : DirichletCharacter ℂ N, IsPrimeWithTwistZero ξ β H d

open scoped Classical in
/-- **Bad primes are rare.** Let `β = 1/2 + 9 δ` with `δ > 0`, and let `a` be a class modulo `N` all
of whose primes are `≡ 7 mod 8` and prime to `N` (this holds if `8 ∣ N` and `a ≡ 7 mod 8` is prime
to `N`). The number of primes `d ≤ X` of the class that are bad (`IsBadPrime`: some `L(s, ξ (·/d))`
with `ξ` modulo `N` has a zero with `re s ≥ β`, `|im s| ≤ H`) is `O(X ^ (1 - δ))`. -/
lemma zero_density_legendreTwist {N : ℕ} [NeZero N] {δ : ℝ} (hδ : 0 < δ) (H : ℝ) {a : ZMod N}
    (h_class : ∀ d : ℕ, d.Prime → (d : ZMod N) = a → d % 8 = 7 ∧ N.Coprime d) :
    (fun X : ℝ ↦ ({d : ℕ | IsBadPrime a (1 / 2 + 9 * δ) H d ∧ (d : ℝ) ≤ X}.ncard : ℝ))
      =O[atTop] (· ^ (1 - δ)) := by
  -- Take `T² = N X`, pass from each `ξ` to the primitive character that induces it, and sum.
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  choose M hMN ψ hM hψ h_induced using
    fun ξ : DirichletCharacter ℂ N ↦ exists_isPrimitive_changeLevel_eq ξ
  let S (ξ : DirichletCharacter ℂ N) (T : ℝ) : Finset ℕ :=
    {d ∈ Ioc 0 ⌊T ^ 2⌋₊ | d % 8 = 7 ∧ (M ξ).Coprime d ∧ M ξ * d ≤ T ^ 2 ∧
      IsPrimeWithTwistZero (ψ ξ) (1 / 2 + 9 * δ) H d}
  choose C hC using fun ξ ↦ exists_card_zero_legendreTwist_le hδ H (hψ ξ)
  have h_tendsto : Tendsto (fun X : ℝ ↦ √(N * X)) atTop atTop :=
    tendsto_sqrt_atTop.comp (tendsto_id.const_mul_atTop hN)
  refine .of_bound ((∑ ξ, C ξ) * N ^ (1 - δ)) ?_
  -- The bounds for all `ξ` hold at `T = √(N X)` once `X` is large.
  filter_upwards [h_tendsto.eventually (eventually_all.2 hC), eventually_ge_atTop (0 : ℝ)]
    with X hX hX_nonneg
  set T : ℝ := √(N * X)
  have hT : T ^ 2 = N * X := sq_sqrt (by positivity)
  have h_pow : T ^ (2 - 2 * δ) = N ^ (1 - δ) * X ^ (1 - δ) := by
    rw [← mul_rpow hN.le hX_nonneg, ← hT, ← rpow_natCast_mul (sqrt_nonneg _), Nat.cast_ofNat,
      mul_sub, mul_one]
  suffices h_subset : {d : ℕ | IsBadPrime a (1 / 2 + 9 * δ) H d ∧ (d : ℝ) ≤ X} ⊆
      (univ.biUnion (S · T) : Finset ℕ) by
    have h_card := Set.ncard_le_ncard h_subset (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset] at h_card
    rw [Real.norm_natCast, Real.norm_of_nonneg (rpow_nonneg hX_nonneg _), mul_assoc, ← h_pow,
      sum_mul]
    calc ({d : ℕ | IsBadPrime a (1 / 2 + 9 * δ) H d ∧ (d : ℝ) ≤ X}.ncard : ℝ)
      _ ≤ ↑(univ.biUnion (S · T)).card := Nat.cast_le.mpr h_card
      _ ≤ ∑ ξ, (#(S ξ T) : ℝ) := by exact_mod_cast card_biUnion_le
      _ ≤ ∑ ξ, C ξ * T ^ (2 - 2 * δ) := sum_le_sum fun ξ _ ↦ hX ξ
  rintro d ⟨⟨hd_class, ξ, h_twist⟩, hd_le⟩
  have hd_prime : Fact d.Prime := h_twist.prime
  obtain ⟨s, h_re, h_im, h_zero⟩ := h_twist.exists_zero
  have hd_pos : 0 < d := hd_prime.out.pos
  obtain ⟨h8, h_coprime⟩ := h_class d hd_prime.out hd_class
  have h_coprime' : (M ξ).Coprime d := h_coprime.of_dvd_left (hMN ξ)
  have h_level_le : (M ξ : ℝ) ≤ N := Nat.cast_le.mpr (le_of_dvd (NeZero.pos N) (hMN ξ))
  have h_cond : (M ξ : ℝ) * d ≤ N * X :=
    mul_le_mul h_level_le hd_le (Nat.cast_nonneg d) hN.le
  -- The `L`-functions of the two twists differ by Euler factors, which do not vanish at `s`.
  have h_level : ξ.legendreTwist d =
      ((ψ ξ).legendreTwist d).changeLevel (Nat.mul_dvd_mul_right (hMN ξ) d) := by
    conv_lhs => rw [← h_induced ξ]
    simp [legendreTwist_eq_mul, ← changeLevel_trans]
  have h_zero' : ((ψ ξ).legendreTwist d).LFunction s = 0 := by
    rw [h_level,
      LFunction_changeLevel _ _ (.inl (legendreTwist_ne_one _ d (by omega) h_coprime'))] at h_zero
    exact (mul_eq_zero.1 h_zero).resolve_right (prod_one_sub_mul_prime_cpow_ne_zero _ (by linarith))
  have h_cond' : (M ξ : ℝ) * d ≤ T ^ 2 := h_cond.trans hT.ge
  have h_one : (1 : ℝ) ≤ M ξ := by
    exact_mod_cast (Nat.succ_le_iff.mpr (NeZero.pos (M ξ)))
  have hd_floor : d ≤ ⌊T ^ 2⌋₊ := Nat.le_floor
    ((le_mul_of_one_le_left (by positivity) h_one).trans h_cond')
  exact mem_biUnion.2 ⟨ξ, mem_univ ξ, mem_filter.2 ⟨mem_Ioc.2 ⟨hd_pos, hd_floor⟩,
    h8, h_coprime', h_cond', ⟨s, h_re, h_im, h_zero'⟩⟩⟩

/-- **Choice of the prime.** Let `β > 1/2`, `H` real and `a` an invertible class mod `N` all of
whose primes are `≡ 7 mod 8` and prime to `N`. For some prime `d` of the class no `L(s, ξ (·/d))`,
`ξ` mod `N`, vanishes in `β ≤ re s`, `|im s| ≤ H`. Here `ξ.legendreTwist d` is `ξ (·/d)`, and
`entireL` is `L`, as the twists are not principal.

The bound on bad primes is played against the divergence of `∑ log p / p` over the class
(Dirichlet), so the prime number theorem for progressions is not needed. -/
lemma exists_entireL_legendreTwist_ne_zero {N : ℕ} [NeZero N] {β : ℝ} (H : ℝ) {a : ZMod N}
    (hβ : 1 / 2 < β) (ha : IsUnit a)
    (h_class : ∀ d : Primes, ((d : ℕ) : ZMod N) = a → (d : ℕ) % 8 = 7 ∧ N.Coprime d) :
    ∃ d : Primes, ((d : ℕ) : ZMod N) = a ∧ ∀ (ξ : DirichletCharacter ℂ N) (s : ℂ),
      β ≤ s.re → |s.im| ≤ H → entireL (ξ.legendreTwist d) s ≠ 0 := by
  classical
  obtain ⟨δ, rfl⟩ : ∃ δ, β = 1 / 2 + 9 * δ := ⟨(β - 1 / 2) / 9, by ring⟩
  have hδ : 0 < δ := by linarith
  have h_count := zero_density_legendreTwist hδ H fun d hd ↦ h_class ⟨d, hd⟩
  obtain ⟨d, hd, hda, h_good⟩ := (Nat.infinite_setOf_prime_and_eq_mod_and_notMem_of_ncard_isBigO
    ha (S := {d | IsBadPrime a (1 / 2 + 9 * δ) H d})
    (B := 1 - δ) (by linarith) h_count).nonempty
  refine ⟨⟨d, hd⟩, hda, fun ξ s h_re h_im h_zero ↦ h_good ?_⟩
  have : Fact d.Prime := ⟨hd⟩
  obtain ⟨h8, h_coprime⟩ := h_class ⟨d, hd⟩ hda
  change d % 8 = 7 at h8
  rw [entireL, ite_eq_right (legendreTwist_ne_one ξ d (by omega) h_coprime)] at h_zero
  exact ⟨hda, ξ, ⟨s, h_re, h_im, h_zero⟩⟩

end New
