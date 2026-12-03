module

public import Lib.Speed
import Lib.General.LinearAlgebra.Eigenvalues
import TauCeti.LinearAlgebra.Matrix.Charpoly.Ribet

/-!
# Amitsur's formula and Ribet's method for matrices over an algebra

We apply Amitsur's formula and Tau Ceti's Ribet polynomial to a matrix of tied rows.
Here `u x` (`x : Y`) is a family of matrix representations of `G`. The
coefficients of their characteristic polynomials, as functions of `x`, lie in an algebra `S` of
functions `Y → L`. 'In the image of `R`' is written `∈ (algebraMap R L).range`. The file ends with
Ribet's element for a square matrix of tied rows, a matrix whose rows give relations modulo a left
ideal whose traces are controlled.

## Main definitions and results

* `New.exists_family_algHom_charpoly_mem`: the group representations assemble into a single
  algebra map whose characteristic polynomials have coefficients in the specified algebra.
* `AlgHom.exists_ribet_polynomial` (Tau Ceti) supplies a polynomial whose constant term is the
  block determinant, whose value annihilates the spanning rows modulo the ideal, and whose
  traces satisfy the two conditions used below.
* `New.Selmer.exists_ribet_element_of_tied_rows`: Ribet's element for a matrix of tied rows, for
  representations `u x` (`x : Y`) of `O[G]` and an algebra `S` of functions `Y → L` that contains
  the constants from `O` and, as functions of `x`, the coefficients of the characteristic
  polynomials of the group elements.
-/

@[expose] public section

namespace New

open Matrix Algebra Submodule Polynomial MonoidAlgebra Finset

variable {O Y σ G L R N Λ : Type*} [CommRing O] [Fintype σ] [DecidableEq σ] [Group G] [CommRing L]
  [Algebra O L] [CommRing R] [Algebra R L]
  {S : Subalgebra R (Y → L)} [Fintype N] [DecidableEq N] [Ring Λ] [Algebra R Λ]

/-- Let `u x` (`x : Y`) be representations of `O[G]` such that the coefficients of the
characteristic polynomials of the group elements, as functions `Y → L` of `x`, lie in the image of
`A`, and let `κ : O → A` agree with `algebraMap O (Y → L)` after `algebraMap A (Y → L)`. Then the
family lifts to an `A`-algebra map `ρ` from `A[G]` to matrices over `Y → L` which (a) is `u x` at
the point `x` on elements coming from `O[G]`, and (b) has all its characteristic polynomials with
coefficients in the image of `A` (Amitsur's formula passes from the group elements to their
span). -/
lemma exists_family_algHom_charpoly_mem {A : Type*} [CommRing A] [Algebra A (Y → L)]
    (u : Y → O[G] →ₐ[O] Matrix σ σ O) (κ : O →+* A)
    (hκ : (algebraMap A (Y → L)).comp κ = algebraMap O (Y → L))
    (h_coeff : ∀ (g : G) (k : ℕ),
      (fun x : Y ↦ ((u x (.single g 1)).map (algebraMap O L)).charpoly.coeff k) ∈
        (algebraMap A (Y → L)).range) :
    ∃ ρ : A[G] →ₐ[A] Matrix σ σ (Y → L),
      (∀ (x : Y) (r : O[G]) (i j : σ), ρ (mapRingHom G κ r) i j x = algebraMap O L (u x r i j)) ∧
      ∀ (a : A[G]) (k : ℕ), (ρ a).charpoly.coeff k ∈ (algebraMap A (Y → L)).range := by
  let uL (x : Y) : G →* Matrix σ σ L :=
    (lift O (Matrix σ σ L) G).symm ((ofId O L).mapMatrix.comp (u x))
  let ρ : A[G] →ₐ[A] Matrix σ σ (Y → L) :=
    lift A (Matrix σ σ (Y → L)) G (piRingEquiv.symm.toMonoidHom.comp (.pi uL))
  have hρ (x : Y) (g : G) (i j : σ) :
      ρ (.single g 1) i j x = algebraMap O L (u x (.single g 1) i j) := by
    change (lift A (Matrix σ σ (Y → L)) G _ (.single g 1)) i j x = _
    rw [lift_single, one_smul]
    rfl
  have hκ_apply (c : O) (x : Y) : algebraMap A (Y → L) (κ c) x = algebraMap O L c :=
    congrFun (RingHom.congr_fun hκ c) x
  refine ⟨ρ, fun x r i j ↦ ?_, amitsur_charpoly_mem_of_span ρ ?_⟩
  · induction r using induction_on with
    | of g =>
      change ρ (mapRingHom G κ (.single g 1)) i j x = algebraMap O L (u x (.single g 1) i j)
      rw [mapRingHom_single, κ.map_one]
      exact hρ x g i j
    | add r r' hr hr' =>
      rw [map_add (mapRingHom G κ), map_add ρ, map_add (u x),
        Matrix.add_apply, Matrix.add_apply, Pi.add_apply, map_add (algebraMap O L),
        hr, hr']
    | smul c r hr =>
      have h_smul : mapRingHom G κ (c • r) = κ c • mapRingHom G κ r := by
        rw [Algebra.smul_def, map_mul (mapRingHom G κ), Algebra.smul_def]
        congr 1
        exact RingHom.congr_fun (mapRingHom_comp_algebraMap (M := G) κ) c
      rw [h_smul, map_smul ρ, Matrix.smul_apply, Algebra.smul_def, Pi.mul_apply, hκ_apply,
        hr, map_smul (u x), Matrix.smul_apply, smul_eq_mul,
        map_mul (algebraMap O L)]
  · -- The group elements span `A[G]`.
    refine eq_top_mono (span_mono ?_) (basis G A).span_eq
    rintro _ ⟨g, rfl⟩ k
    obtain ⟨c, hc⟩ := h_coeff g k
    refine ⟨c, hc.trans (funext fun x ↦ ?_)⟩
    have h_eval : (u x (.single g 1)).map (algebraMap O L) =
        (ρ (.single g 1)).map (Pi.evalRingHom (fun _ ↦ L) x) := by
      ext i j
      exact (hρ x g i j).symm
    change ((u x (.single g 1)).map (algebraMap O L)).charpoly.coeff k =
      (ρ (.single g 1)).charpoly.coeff k x
    rw [h_eval, charpoly_map, Polynomial.coeff_map, Pi.evalRingHom_apply]


/-- Suppose that every matrix `χ c` is, after reindexing along `blockEquiv`, the block `ψ c` plus
the diagonal matrix of the `η e c`. Then the determinant of a matrix `M` over `A`, read through `χ`
as a block matrix, is the product of its determinants through `ψ` and through the `η e`. -/
lemma Selmer.det_comp_map_eq_mul_prod {R A ι r : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    [Fintype r] [DecidableEq r] {t : ℕ} (blockEquiv : r ⊕ Fin t ≃ σ) {χ : A → Matrix σ σ R}
    {ψ : A → Matrix r r R} {η : Fin t → A → R}
    (hχ : ∀ c : A, χ c = reindex blockEquiv blockEquiv
      (fromBlocks (ψ c) 0 0 (diagonal fun e : Fin t ↦ η e c)))
    (M : Matrix ι ι A) :
    (Matrix.comp ι ι σ σ R (M.map χ)).det =
      (Matrix.comp ι ι r r R (M.map ψ)).det * ∏ e : Fin t, (M.map (η e)).det := by
  let blockEquiv' : ι × r ⊕ ι × Fin t ≃ ι × σ :=
    (Equiv.prodSumDistrib ι r (Fin t)).symm.trans (.prodCongr (.refl ι) blockEquiv)
  have h_blocks : (Matrix.comp ι ι σ σ R (M.map χ)).submatrix blockEquiv' blockEquiv' =
      fromBlocks (Matrix.comp ι ι r r R (M.map ψ)) 0 0 (blockDiagonal fun e ↦ M.map (η e)) := by
    ext1 (a | a) (b | b) <;> simp [blockEquiv', hχ, blockDiagonal, diagonal]
  rw [← det_submatrix_equiv_self blockEquiv', h_blocks, det_fromBlocks_zero₂₁, det_blockDiagonal]

/-- The elements of `Λ` whose traces against every element of `Λ`, through `ρ`, lie in `𝒥`. They
form a two-sided ideal, as traces are cyclic. -/
def Selmer.traceIdeal (ρ : Λ →ₐ[R] Matrix σ σ L) (𝒥 : Submodule R L) : TwoSidedIdeal Λ :=
  .mk' {w | ∀ s : Λ, (ρ (w * s)).trace ∈ 𝒥}
    (fun s ↦ by rw [zero_mul, map_zero ρ, trace_zero]; exact zero_mem 𝒥)
    (fun hw hw' s ↦ by rw [add_mul, map_add ρ, trace_add]; exact add_mem (hw s) (hw' s))
    (fun hw s ↦ by rw [neg_mul, map_neg ρ, trace_neg]; exact neg_mem (hw s))
    (fun {w w'} hw' s ↦ by
      rw [mul_assoc, map_mul ρ, trace_mul_comm, ← map_mul ρ, mul_assoc]
      exact hw' (s * w))
    (fun {w w'} hw s ↦ by rw [mul_assoc]; exact hw (w' * s))

/-- An element `w` lies in `traceIdeal ρ 𝒥` if and only if the traces of all `ρ (w s)` lie in
`𝒥`. -/
lemma Selmer.mem_traceIdeal {ρ : Λ →ₐ[R] Matrix σ σ L} {𝒥 : Submodule R L} {w : Λ} :
    w ∈ Selmer.traceIdeal ρ 𝒥 ↔ ∀ s : Λ, (ρ (w * s)).trace ∈ 𝒥 := by
  rw [Selmer.traceIdeal, TwoSidedIdeal.mem_mk', Set.mem_ofPred_eq]

namespace Selmer

section TraceMul

variable {A : Type*} [CommSemiring A] [Algebra A (Y → L)] (u : Y → O[G] →ₐ[O] Matrix σ σ O)
  (κ : O →+* A) (ρ : A[G] →ₐ[A] Matrix σ σ (Y → L))
  (hρ : ∀ (x : Y) (r : O[G]) (i j : σ), ρ (mapRingHom G κ r) i j x = algebraMap O L (u x r i j))
  (𝒥 : Submodule A (Y → L))
include hρ

/-- Let `u x` (`x : Y`) be representations of `O[G]`, and let `ρ` be a representation of `A[G]`
over `Y → L` that is `u x` at the point `x` on elements coming from `O[G]` along `κ`. If the
trace of `u x (w g)`, as a function of `x`, lies in `𝒥` for every group element `g`, then the
trace of `ρ (b w)` lies in `𝒥` for every `b : A[G]`. -/
private lemma trace_mul_mem_of_forall_trace_mem {w : O[G]}
    (hw : ∀ g : G, (fun x : Y ↦ algebraMap O L (u x w * u x (.single g 1)).trace) ∈ 𝒥)
    (b : A[G]) :
    (ρ (b * mapRingHom G κ w)).trace ∈ 𝒥 := by
  induction b using induction_on with
  | of g =>
    have h_trace : (ρ (MonoidAlgebra.of A G g * mapRingHom G κ w)).trace =
        fun x : Y ↦ algebraMap O L (u x w * u x (.single g 1)).trace := by
      have hg : MonoidAlgebra.of A G g = mapRingHom G κ (.single g 1) := by
        rw [mapRingHom_single, κ.map_one]
        rfl
      rw [hg, ← map_mul (mapRingHom G κ)]
      funext x
      rw [trace_mul_comm (u x w), ← map_mul (u x)]
      simp only [Matrix.trace, diag_apply, Finset.sum_apply, map_sum, hρ]
    rw [h_trace]
    exact hw g
  | add b b' hb hb' =>
    rw [add_mul, map_add ρ, trace_add]
    exact add_mem hb hb'
  | smul c b hb =>
    rw [smul_mul_assoc, map_smul ρ, trace_smul]
    exact 𝒥.smul_mem c hb

/-- Let `u x` (`x : Y`) be representations of `O[G]`, and let `ρ` be a representation of `A[G]`
over `Y → L` that is `u x` at the point `x` on elements coming from `O[G]` along `κ`. If `r` lies in
the left ideal spanned by the `w` such that the trace of `u x (w g)`, as a function of `x`, lies in
`𝒥` for every group element `g`, then the trace of `ρ (b r)` lies in `𝒥` for every `b : A[G]`. -/
lemma trace_mul_mem_of_mem_span {r : O[G]}
    (hr : r ∈ span O[G] {w : O[G] | ∀ g : G,
      (fun x : Y ↦ algebraMap O L (u x w * u x (.single g 1)).trace) ∈ 𝒥})
    (b : A[G]) :
    (ρ (b * mapRingHom G κ r)).trace ∈ 𝒥 := by
  induction hr using span_induction generalizing b with
  | mem r hr => exact trace_mul_mem_of_forall_trace_mem u κ ρ hρ 𝒥 hr b
  | zero =>
    rw [map_zero (mapRingHom G κ), mul_zero, map_zero ρ, trace_zero]
    exact zero_mem 𝒥
  | add r r' _ _ hr hr' =>
    rw [map_add (mapRingHom G κ), mul_add, map_add ρ, trace_add]
    exact add_mem (hr b) (hr' b)
  | smul s r _ hr =>
    rw [smul_eq_mul, map_mul (mapRingHom G κ), ← mul_assoc]
    exact hr (b * mapRingHom G κ s)

end TraceMul

end Selmer

/-- Where `ρ₁ ρ₀` acts as `0`, `ρ₁ P(ρ₀)` acts as `P(0) ρ₁`: at a point `x` where every entry of
`ρ (ρ₁ ρ₀)` vanishes, the trace of `ρ (ρ₁ P(ρ₀))` is `P(0)` times the trace of `ρ ρ₁`. -/
lemma Selmer.trace_mul_aeval_apply {A Λ : Type*} [CommSemiring A] {instR : Semiring Λ}
    {instAL : Algebra A Λ} [Algebra A (Y → L)] (ρ : Λ →ₐ[A] Matrix σ σ (Y → L)) (ρ₀ ρ₁ : Λ)
    (P : A[X]) (x : Y) (h_zero : ∀ i j : σ, ρ (ρ₁ * ρ₀) i j x = 0) :
    (ρ (ρ₁ * aeval ρ₀ P)).trace x = algebraMap A (Y → L) (P.coeff 0) x * (ρ ρ₁).trace x := by
  let _ := instR
  let _ := instAL
  have h_split : ρ₁ * aeval ρ₀ P =
      ρ₁ * ρ₀ * aeval ρ₀ P.divX + algebraMap A Λ (P.coeff 0) * ρ₁ := by
    conv_lhs => rw [← P.X_mul_divX_add]
    rw [aeval_add, aeval_mul, aeval_X, aeval_C, mul_add, mul_assoc, Algebra.commutes]
  have h_vanish : (ρ (ρ₁ * ρ₀) * ρ (aeval ρ₀ P.divX)).trace x = 0 := by
    simp only [Matrix.trace, diag_apply, Matrix.mul_apply, Finset.sum_apply, Pi.mul_apply, h_zero,
      zero_mul, sum_const_zero]
  rw [h_split, map_add ρ, map_mul ρ (ρ₁ * ρ₀), map_mul ρ (algebraMap A Λ _),
    ρ.commutes, ← Algebra.smul_def, trace_add, trace_smul, Pi.add_apply, h_vanish, zero_add,
    Algebra.smul_def, Pi.mul_apply]

/-- Cayley–Hamilton for a family. Let `ρ` be a representation of `Λ` over `Y → L` whose
characteristic polynomials have their coefficients in the image of `A`, and let `w' : Λ` act
through `ρ` as `u x w` at each point `x`. Then the function `x ↦ det (u x w)` is the image of an
element `D` of `A`, and `ρ` sends some left multiple of `w'` to the scalar matrix `D`. -/
lemma Selmer.exists_mul_eq_algebraMap_det {A Λ : Type*} [CommRing A] [Ring Λ]
    {instAL : Algebra A Λ} [Algebra A (Y → L)] (u : Y → O[G] →ₐ[O] Matrix σ σ O)
    (ρ : Λ →ₐ[A] Matrix σ σ (Y → L))
    (h_charpoly : ∀ (a : Λ) (k : ℕ), (ρ a).charpoly.coeff k ∈ (algebraMap A (Y → L)).range)
    (w : O[G]) (w' : Λ) (hρw : ∀ (x : Y) (i j : σ), ρ w' i j x = algebraMap O L (u x w i j)) :
    ∃ D : A, (algebraMap A (Y → L) D = fun x : Y ↦ algebraMap O L (u x w).det) ∧
      ∃ v : Λ, ρ (v * w') = algebraMap A (Matrix σ σ (Y → L)) D := by
  let _ := instAL
  obtain ⟨v, D, hD, hv, -⟩ := exists_adjugate_of_charpoly_mem ρ h_charpoly w'
  refine ⟨D, funext fun x ↦ ?_, v, ?_⟩
  · change Pi.evalRingHom (fun _ : Y ↦ L) x (algebraMap A (Y → L) D) = algebraMap O L (u x w).det
    rw [← hD, RingHom.map_det, RingHom.map_det, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply]
    congr 1
    ext i j
    exact hρw x i j
  · rw [map_mul ρ, hv, Algebra.algebraMap_eq_smul_one]

private lemma Selmer.det_mem_of_coeff_mem_aux {A : Type*} [CommRing A] [Algebra A (Y → L)]
    (u : Y → O[G] →ₐ[O] Matrix σ σ O) (κ : O →+* A)
    (hκ : (algebraMap A (Y → L)).comp κ = algebraMap O (Y → L))
    (h_coeff : ∀ (g : G) (k : ℕ),
      (fun x : Y ↦ ((u x (.single g 1)).map (algebraMap O L)).charpoly.coeff k) ∈
        (algebraMap A (Y → L)).range)
    (w : O[G]) :
    (fun x : Y ↦ algebraMap O L (u x w).det) ∈ (algebraMap A (Y → L)).range := by
  obtain ⟨ρ, hρ, h_charpoly⟩ := exists_family_algHom_charpoly_mem u κ hκ h_coeff
  obtain ⟨D, hD, -⟩ := Selmer.exists_mul_eq_algebraMap_det u ρ h_charpoly w (mapRingHom G κ w)
    (fun x i j ↦ hρ x w i j)
  exact ⟨D, hD⟩

/-- Let `u x` (`x : Y`) be representations of `O[G]`, and let `κ : O → S` send an element of `O` to
the constant function. If the coefficients of the characteristic polynomials of the group elements,
as functions `Y → L` of `x`, lie in the subalgebra `S`, then so does the determinant of every
`w : O[G]`. -/
lemma Selmer.det_mem_of_coeff_mem (u : Y → O[G] →ₐ[O] Matrix σ σ O) (κ : O →+* S)
    (hκ : (algebraMap S (Y → L)).comp κ = algebraMap O (Y → L))
    (h_coeff : ∀ (g : G) (k : ℕ),
      (fun x : Y ↦ ((u x (.single g 1)).map (algebraMap O L)).charpoly.coeff k) ∈ S)
    (w : O[G]) :
    (fun x : Y ↦ algebraMap O L (u x w).det) ∈ S := by
  obtain ⟨D, hD⟩ :=
    Selmer.det_mem_of_coeff_mem_aux u κ hκ (fun g k ↦ ⟨⟨_, h_coeff g k⟩, rfl⟩) w
  rw [← hD]
  exact D.property

/-- A ring homomorphism `f` sends the left ideal spanned by the `y i` into the left ideal spanned by
the `f (y i)`. -/
lemma Selmer.map_mem_span_range {A B ι : Type*} [Ring A] [Ring B] (f : A →+* B)
    (y : ι → A) {w : A} (hw : w ∈ span A (Set.range y)) :
    f w ∈ span B (Set.range (f ∘ y)) := by
  simpa only [Ideal.map_span, Set.range_comp] using
    (Ideal.mem_map_of_mem f (I := Ideal.span (Set.range y)) hw)

/-- Let `χ` be, after reindexing by `blockEquiv`, the block sum of `ψ` and the characters `η e`. If
`ρ₁` vanishes under `ψ` and under every character but `η 0`, and `ρ₀` vanishes under `η 0`, then
`χ (ρ₁ ρ₀) = 0`. -/
lemma Selmer.map_mul_eq_zero_of_blocks {A r : Type*} [Semiring A] [Algebra O A] [Fintype r]
    [DecidableEq r] {t : ℕ} [NeZero t] (blockEquiv : r ⊕ Fin t ≃ σ) (χ : A →ₐ[O] Matrix σ σ O)
    (ψ : A →ₐ[O] Matrix r r O) (η : Fin t → A →ₐ[O] O)
    (hχ : ∀ w : A, χ w = reindex blockEquiv blockEquiv
      (fromBlocks (ψ w) 0 0 (diagonal fun e : Fin t ↦ η e w)))
    {ρ₀ ρ₁ : A} {μ₀ : O} (hψ₁ : ψ ρ₁ = 0) (hη₁ : ∀ e : Fin t, η e ρ₁ = if e = 0 then μ₀ else 0)
    (hη₀ : η 0 ρ₀ = 0) :
    χ (ρ₁ * ρ₀) = 0 := by
  have h_η (e : Fin t) : η e (ρ₁ * ρ₀) = 0 := by
    rw [map_mul, hη₁]
    split_ifs with he
    · rw [he, hη₀, mul_zero]
    · rw [zero_mul]
  have h_ψ : ψ (ρ₁ * ρ₀) = 0 := by rw [map_mul, hψ₁, zero_mul]
  simp only [hχ, h_ψ, h_η, diagonal_zero, fromBlocks_zero, reindex_apply, submatrix_zero,
    Pi.zero_apply]

/-- If each entry of `B *ᵥ y` is an element of the span of the trace-tied elements plus a
combination of the `y j` times `ρ₀`, then after `mapRingHom G κ` each entry is an element of
`Selmer.traceIdeal ρ 𝒥` plus a combination of the images of the `y j` times the image of `ρ₀`. -/
private lemma Selmer.exists_mem_traceIdeal_of_tied_rows {A n : Type*} [CommRing A]
    [Algebra A (Y → L)] [Fintype n] (u : Y → O[G] →ₐ[O] Matrix σ σ O) (κ : O →+* A)
    (ρ : A[G] →ₐ[A] Matrix σ σ (Y → L))
    (hρ : ∀ (x : Y) (r : O[G]) (i j : σ), ρ (mapRingHom G κ r) i j x = algebraMap O L (u x r i j))
    (𝒥 : Submodule A (Y → L)) (y : n → O[G]) (ρ₀ : O[G]) (B : Matrix n n O[G])
    (hB_tied : ∀ i : n,
      ∃ a ∈ span O[G] {w : O[G] | ∀ g : G,
        (fun x : Y ↦ algebraMap O L (u x w * u x (.single g 1)).trace) ∈ 𝒥},
      ∃ z ∈ span O[G] (Set.range y), (B *ᵥ y) i = a + z * ρ₀)
    (i : n) :
    ∃ a ∈ Selmer.traceIdeal ρ 𝒥, ∃ z ∈ span A[G] (Set.range (mapRingHom G κ ∘ y)),
      (B.map (mapRingHom G κ) *ᵥ mapRingHom G κ ∘ y) i = a + z * mapRingHom G κ ρ₀ := by
  obtain ⟨a, ha, z, hz, h_eq⟩ := hB_tied i
  have h_a : mapRingHom G κ a ∈ Selmer.traceIdeal ρ 𝒥 := Selmer.mem_traceIdeal.2 fun s ↦ by
    rw [map_mul ρ, trace_mul_comm, ← map_mul ρ]
    exact Selmer.trace_mul_mem_of_mem_span u κ ρ hρ 𝒥 ha s
  refine ⟨mapRingHom G κ a, h_a, mapRingHom G κ z, Selmer.map_mem_span_range _ y hz, ?_⟩
  rw [← map_mul (mapRingHom G κ), ← map_add (mapRingHom G κ), ← h_eq]
  simp only [mulVec, dotProduct, Matrix.map_apply, Function.comp_apply, map_sum,
    map_mul (mapRingHom G κ)]

/-- Let `ρ : A[G] →ₐ[A] Matrix σ σ (Y → L)` restrict along `κ : O →+* A` to `u` at each point
(`hρ`), let `B : Matrix N N O[G]`, and let `P : A[X]` have constant term `P.eval 0` equal to
`det (comp (B.map ρ))` (`hP`). If `u x` is the block sum of `ψ` and the characters `η e`
(`hu_block`), `ρ₁` acts as `μ₀` on `η 0` and vanishes on `ψ` and the other `η e` (`hψ₁`, `hη₁`),
and `ρ₀` vanishes on `η 0` (`hη₀`), then `f : A`, whose image is the trace of `ρ (ρ₁ P(ρ₀))`
(`hf`), takes at `x` the value `μ₀ * det (comp (B.map ψ)) * ∏ e, det (B.map (η e))`. -/
private lemma Selmer.eval_ribet_element_of_blocks {A r : Type*} [CommRing A] [Algebra A (Y → L)]
    [Fintype r] [DecidableEq r] {t : ℕ} [NeZero t] (blockEquiv : r ⊕ Fin t ≃ σ)
    (u : Y → O[G] →ₐ[O] Matrix σ σ O) (κ : O →+* A) (ρ : A[G] →ₐ[A] Matrix σ σ (Y → L))
    (hρ : ∀ (x : Y) (w : O[G]) (i j : σ), ρ (mapRingHom G κ w) i j x = algebraMap O L (u x w i j))
    {B : Matrix N N O[G]} {P : A[X]}
    (hP : algebraMap A (Y → L) (P.eval 0) =
      (comp N N σ σ (Y → L) ((B.map (mapRingHom G κ)).map ρ)).det)
    {ρ₀ ρ₁ : O[G]} {f : A}
    (hf : algebraMap A (Y → L) f = (ρ (mapRingHom G κ ρ₁ * aeval (mapRingHom G κ ρ₀) P)).trace)
    (x : Y) (ψ : O[G] →ₐ[O] Matrix r r O) (η : Fin t → O[G] →ₐ[O] O)
    (hu_block : ∀ w : O[G],
      u x w = reindex blockEquiv blockEquiv
        (fromBlocks (ψ w) 0 0 (diagonal fun e : Fin t ↦ η e w)))
    (hψ₁ : ψ ρ₁ = 0) {μ₀ : O} (hη₁ : ∀ e : Fin t, η e ρ₁ = if e = 0 then μ₀ else 0)
    (hη₀ : η 0 ρ₀ = 0) :
    algebraMap A (Y → L) f x = algebraMap O L
      (μ₀ * (comp N N r r O (B.map ψ)).det * ∏ e : Fin t, (B.map (η e)).det) := by
  let ι : O[G] →+* A[G] := mapRingHom G κ
  have h_zero : u x (ρ₁ * ρ₀) = 0 :=
    Selmer.map_mul_eq_zero_of_blocks blockEquiv (u x) ψ η hu_block hψ₁ hη₁ hη₀
  have h_zero_x (i k : σ) : ρ (ι ρ₁ * ι ρ₀) i k x = 0 := by
    rw [← map_mul ι, hρ, h_zero, Matrix.zero_apply, map_zero]
  have h_value : algebraMap A (Y → L) f x =
      algebraMap A (Y → L) (P.coeff 0) x * algebraMap O L (u x ρ₁).trace := by
    rw [hf, Selmer.trace_mul_aeval_apply ρ (ι ρ₀) (ι ρ₁) P x h_zero_x]
    congr 1
    simp only [Matrix.trace, diag_apply, Finset.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ hρ x ρ₁ i i
  have h_coeff0 :
      algebraMap A (Y → L) (P.coeff 0) x = algebraMap O L (comp N N σ σ O (B.map (u x))).det := by
    rw [coeff_zero_eq_eval_zero]
    change Pi.evalRingHom (fun _ : Y ↦ L) x (algebraMap A (Y → L) (P.eval 0)) = _
    rw [hP, RingHom.map_det, RingHom.map_det, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply]
    congr 1
    ext ⟨i, a⟩ ⟨j, b⟩
    exact hρ x (B i j) a b
  have h_μ : (u x ρ₁).trace = μ₀ := by
    simp only [hu_block, hψ₁, hη₁, Matrix.trace, diag_apply, reindex_apply, submatrix_apply,
      ← blockEquiv.sum_comp, Equiv.symm_apply_apply, Fintype.sum_sum_type, fromBlocks_apply₁₁,
      fromBlocks_apply₂₂, Matrix.zero_apply, sum_const_zero, zero_add, diagonal_apply_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have h_det : (comp N N σ σ O (B.map (u x))).det =
      (comp N N r r O (B.map ψ)).det * ∏ e : Fin t, (B.map (η e)).det :=
    Selmer.det_comp_map_eq_mul_prod blockEquiv hu_block B
  rw [h_value, h_coeff0, h_μ, h_det, ← map_mul (algebraMap O L), mul_comm, mul_assoc]

private lemma Selmer.exists_ribet_element_of_tied_rows_aux {A r : Type*} [CommRing A]
    [Algebra A (Y → L)] [Fintype r] [DecidableEq r] {t : ℕ} [NeZero t]
    (blockEquiv : r ⊕ Fin t ≃ σ) (u : Y → O[G] →ₐ[O] Matrix σ σ O) (κ : O →+* A)
    (hκ : (algebraMap A (Y → L)).comp κ = algebraMap O (Y → L))
    (h_coeff : ∀ (g : G) (k : ℕ),
      (fun x : Y ↦ ((u x (.single g 1)).map (algebraMap O L)).charpoly.coeff k) ∈
        (algebraMap A (Y → L)).range)
    (𝒥 : Submodule A (Y → L)) (y : N → O[G]) (ρ₀ ρ₁ : O[G]) (B : Matrix N N O[G])
    (hB_tied : ∀ i : N,
      ∃ a ∈ span O[G] {w : O[G] | ∀ g : G,
        (fun x : Y ↦ algebraMap O L (u x w * u x (.single g 1)).trace) ∈ 𝒥},
      ∃ z ∈ span O[G] (Set.range y), (B *ᵥ y) i = a + z * ρ₀)
    {𝓧 : Set Y} (ψ : 𝓧 → O[G] →ₐ[O] Matrix r r O) (η : Fin t → O[G] →ₐ[O] O)
    (hu_block : ∀ (x : 𝓧) (w : O[G]),
      u x w = reindex blockEquiv blockEquiv
        (fromBlocks (ψ x w) 0 0 (diagonal fun e : Fin t ↦ η e w)))
    (hψ₁ : ∀ x : 𝓧, ψ x ρ₁ = 0) {μ₀ : O} (hη₁ : ∀ e : Fin t, η e ρ₁ = if e = 0 then μ₀ else 0)
    (hη₀ : η 0 ρ₀ = 0) :
    ∃ f : A,
      (∀ w ∈ span O[G] (Set.range y),
        algebraMap A (Y → L) f * (fun x : Y ↦ algebraMap O L (u x w).det) ∈ 𝒥) ∧
      ∀ x : 𝓧, algebraMap A (Y → L) f x = algebraMap O L
        (μ₀ * (comp N N r r O (B.map (ψ x))).det * ∏ e : Fin t, (B.map (η e)).det) := by
  let ι : O[G] →+* A[G] := mapRingHom G κ
  obtain ⟨ρ, hρι, h_charpoly⟩ := exists_family_algHom_charpoly_mem u κ hκ h_coeff
  let 𝔞 : TwoSidedIdeal A[G] := Selmer.traceIdeal ρ 𝒥
  have mem_𝔞 (w : A[G]) : w ∈ 𝔞 ↔ ∀ s : A[G], (ρ (w * s)).trace ∈ 𝒥 := Selmer.mem_traceIdeal
  have h_span (w : O[G]) (hw : w ∈ span O[G] (Set.range y)) :
      ι w ∈ span A[G] (Set.range (ι ∘ y)) :=
    Selmer.map_mem_span_range ι y hw
  have h_rows := Selmer.exists_mem_traceIdeal_of_tied_rows u κ ρ hρι 𝒥 y ρ₀ B hB_tied
  have h_top : span A {w : A[G] | ∀ k : ℕ,
      (ρ w).charpoly.coeff k ∈ (algebraMap A (Y → L)).range} = ⊤ :=
    top_unique fun w _ ↦ subset_span (h_charpoly w)
  have h_ker (w : A[G]) (hw : ρ w = 0) : w ∈ 𝔞 := (mem_𝔞 w).2 fun s ↦ by
    rw [map_mul ρ, hw, zero_mul, trace_zero]
    exact zero_mem 𝒥
  obtain ⟨P, hP, -, h_tr, h_δ⟩ :=
    ρ.exists_ribet_polynomial h_top 𝔞 h_ker (ι ∘ y) (ι ρ₀) (B.map ι) h_rows
  obtain ⟨f, hf⟩ := h_tr (ι ρ₁)
  refine ⟨f, fun w hw ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨D, hD, v, hv⟩ :=
      Selmer.exists_mul_eq_algebraMap_det u ρ h_charpoly w (ι w) (fun x i j ↦ hρι x w i j)
    obtain ⟨b, hb, hb_eq⟩ := h_δ (ι ρ₁) D ⟨v * ι w, smul_mem _ v (h_span w hw), hv⟩
    rw [← hD, mul_comm, hf, hb_eq, ← mul_one b]
    exact (mem_𝔞 b).1 hb 1
  · exact Selmer.eval_ribet_element_of_blocks blockEquiv u κ ρ hρι hP hf x (ψ x) η
      (hu_block x) (hψ₁ x) hη₁ hη₀

/-- Ribet's element for a matrix of tied rows. Let `u x` (`x : Y`) be representations of `O[G]`, and
let `S` be an algebra of functions `Y → L` that contains the constants from `O` and, as functions of
`x`, the coefficients of the characteristic polynomials of the group elements. Let `𝒥` be an
`S`-module of functions `Y → L`, `I` the left ideal spanned by `y`, and `𝔞` the left ideal spanned
by the elements whose traces against every group element lie in `𝒥`. Let `B` be a square matrix,
indexed like `y` by the finite type `N`, of tied rows: the entries of `B y` lie in `𝔞 + I ρ₀`.
Suppose that for `x ∈ 𝓧`, `u x` is, after reindexing along `blockEquiv`, the block `ψ x` plus the
characters `η e`, that `ρ₁` is `μ₀` on `η 0` and zero on the other summands, and that `ρ₀` is zero
on `η 0`. Then one `f : S` multiplies `det (u x w)` into `𝒥` for every `w ∈ I`, and its value at
`x ∈ 𝓧` is `μ₀ det (ψ x B) ∏ det (η e B)`. -/
lemma Selmer.exists_ribet_element_of_tied_rows {r : Type*} [Fintype r] [DecidableEq r] {t : ℕ}
    [NeZero t] (blockEquiv : r ⊕ Fin t ≃ σ) (u : Y → O[G] →ₐ[O] Matrix σ σ O) (κ : O →+* S)
    (hκ : (algebraMap S (Y → L)).comp κ = algebraMap O (Y → L))
    (h_coeff : ∀ (g : G) (k : ℕ),
      (fun x : Y ↦ ((u x (.single g 1)).map (algebraMap O L)).charpoly.coeff k) ∈ S)
    (𝒥 : Submodule S (Y → L)) (y : N → O[G]) (ρ₀ ρ₁ : O[G]) (B : Matrix N N O[G])
    (hB_tied : ∀ i : N,
      ∃ a ∈ span O[G] {w : O[G] | ∀ g : G,
        (fun x : Y ↦ algebraMap O L (u x w * u x (.single g 1)).trace) ∈ 𝒥},
      ∃ z ∈ span O[G] (Set.range y), (B *ᵥ y) i = a + z * ρ₀)
    {𝓧 : Set Y} (ψ : 𝓧 → O[G] →ₐ[O] Matrix r r O) (η : Fin t → O[G] →ₐ[O] O)
    (hu_block : ∀ (x : 𝓧) (w : O[G]),
      u x w = reindex blockEquiv blockEquiv
        (fromBlocks (ψ x w) 0 0 (diagonal fun e : Fin t ↦ η e w)))
    (hψ₁ : ∀ x : 𝓧, ψ x ρ₁ = 0) {μ₀ : O} (hη₁ : ∀ e : Fin t, η e ρ₁ = if e = 0 then μ₀ else 0)
    (hη₀ : η 0 ρ₀ = 0) :
    ∃ f : S,
      (∀ w ∈ span O[G] (Set.range y),
        (f : Y → L) * (fun x : Y ↦ algebraMap O L (u x w).det) ∈ 𝒥) ∧
      ∀ x : 𝓧, (f : Y → L) x = algebraMap O L
        (μ₀ * (comp N N r r O (B.map (ψ x))).det * ∏ e : Fin t, (B.map (η e)).det) :=
  Selmer.exists_ribet_element_of_tied_rows_aux blockEquiv u κ hκ
    (fun g k ↦ ⟨⟨_, h_coeff g k⟩, rfl⟩) 𝒥 y ρ₀ ρ₁ B hB_tied ψ η hu_block hψ₁ hη₁ hη₀

end New
