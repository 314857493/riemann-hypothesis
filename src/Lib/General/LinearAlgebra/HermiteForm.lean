module

public import Lib.General.LinearAlgebra.IntegralLattices
import TauCeti.LinearAlgebra.Matrix.HermiteNormalForm.Valuation.Pair
import TauCeti.Order.Preorder.Finite

/-!
# Hermite forms over valuation pairs and integral matrices over valued fields

We reduce the columns and rows of matrices over a ring `A` by invertible matrices over a subring
`R`, under the hypothesis `New.IsValuationPair`. It says that any two elements `a, b` of `A` are
`R`-multiples of `a - e * (a - b)` for some idempotent `e` of `R`. It holds for `R = ⊤` whenever
divisibility in `A` is total. For a field with a valuation into an ordered group with zero, we bound
the entries of matrix products and give a determinant test for integral invertible matrices.

## Main definitions and results

* `New.IsValuationPair.hermite`: Hermite form `y = U_ι * D` with `U ∈ GL_n(R)`, `D` block
  triangular.
* `New.IsValuationPair.exists_isPrimitiveMatrix_mul`: a matrix with a left inverse becomes primitive
  (`New.IsPrimitiveMatrix`) after multiplication by an invertible block triangular matrix.
* `New.IsValuationPair.exists_mul_clear_cols`: the transposed form, clearing the columns outside
  the image of `ι`.
* `New.mem_intGL_iff_det`: `g` lies in `New.intGL n 𝒪[F]` (the image of `GL n 𝒪[F]` in `GL n F`) iff
  its entries are integral and `v (det g) = 1`.

Notions from other files:
* `New.intGL n R`: the subgroup `GL_n(R)` of `GL_n(A)` of matrices that have their entries and
  those of their inverse in the subring `R`.
* `New.transvectionGL`: for distinct indices `i, j` and `a` in `A`, the element `1 + aE_{ij}` of
  `GL_n(A)`, with inverse `1 − aE_{ij}`.
* `New.IsPrimitiveMatrix R X`: `X` has entries in `R` and a left inverse with entries in `R`.

## Relation to the literature

The property `New.IsValuationPair` and the Smith normal form are in
`Lib.General.LinearAlgebra.IntegralLattices`.
-/

@[expose] public section

/-!
## Hermite forms over valuation pairs

`New.intGL` is `GL_n(R)` inside `GL_n(A)`; `wt` orders the columns, and an embedding `ι` picks the
pivot row of each column.
-/

section Hermite

open Matrix Finset ValuationRing

namespace New

variable {A n k : Type*} [CommRing A] {R : Subring A} [Fintype n] [DecidableEq n]

/-- The transvection `1 + a E_{ij}` with `a` in the subring `R` lies in `GL_n(R)`. -/
lemma transvectionGL_mem_intGL {i j : n} {a : A} (hij : i ≠ j) (ha : a ∈ R) :
    transvectionGL hij a ∈ intGL n R := by
  -- the entries of `1 ± a E_{ij}` are `0`, `1` or `±a`
  refine mem_intGL.2 ⟨fun r c ↦ ?_, fun r c ↦ ?_⟩ <;>
    aesop (add simp [Matrix.one_apply, single, transvection, transvectionGL])

/-- If divisibility in `A` is total, then `A` is a valuation pair with its top subring. -/
lemma isValuationPair_top [PreValuationRing A] : IsValuationPair (⊤ : Subring A) :=
  isValuationPair_iff.mpr Subring.isValuationPair_top

/-- Let `(A, R)` be a valuation pair: any `u, v` in `A` are `R`-multiples of `u - e * (u - v)` for
some idempotent `e` of `R`. For rows `i₀ ≠ i` of a matrix `y` over `A` and a column `a`, some `W`
in `GL_n(R)` makes the entry `(i, a)` of `W * y` zero, changes no row other
than `i₀` and `i`, and changes no column in which both rows vanish. -/
lemma IsValuationPair.exists_row_op (hR : IsValuationPair R) {i₀ i : n} (hne : i₀ ≠ i)
    (y : Matrix n k A) (a : k) :
    ∃ W ∈ intGL n R,
      (W.val * y) i a = 0 ∧
      (∀ (r : n) (j : k), r ≠ i₀ → r ≠ i → (W.val * y) r j = y r j) ∧
      ∀ (r : n) (j : k), y i₀ j = 0 → y i j = 0 → (W.val * y) r j = y r j := by
  obtain ⟨W, hzero, hrow, hfix⟩ :=
    (isValuationPair_iff.mp hR).exists_mulVec_apply_eq_zero hne (y.col a)
  exact ⟨W.map R.subtype, ⟨W, rfl⟩, hzero, fun r j hr₀ hr ↦ hrow (y.col j) r hr₀ hr,
    fun r j hj₀ hj ↦ congrFun (hfix (y.col j) hj₀ hj) r⟩

/-- Let `(A, R)` be a valuation pair (any `u, v` in `A` are `R`-multiples of `u - e * (u - v)` for
some idempotent `e` of `R`). For a matrix `y` over `A`, a column `a`, a row `i₀` and a
finite set `t` of other rows, some `W` in `GL_n(R)` makes the entries of `W * y` in column `a` and
rows `t` zero, and changes no column in which `i₀` and all rows in `t` vanish. -/
lemma IsValuationPair.exists_clear_col (hR : IsValuationPair R) (y : Matrix n k A) (a : k)
    {i₀ : n} {t : Finset n} (hi₀ : i₀ ∉ t) :
    ∃ W ∈ intGL n R, (∀ i ∈ t, (W.val * y) i a = 0) ∧
      ∀ j : k, y i₀ j = 0 → (∀ i ∈ t, y i j = 0) → ∀ r : n, (W.val * y) r j = y r j := by
  obtain ⟨W, hzero, hfix⟩ :=
    (isValuationPair_iff.mp hR).exists_mulVec_eq_zero_on (y.col a) hi₀
  exact ⟨W.map R.subtype, ⟨W, rfl⟩, hzero, fun j hj hrows r ↦ congrFun (hfix (y.col j) hj hrows) r⟩

variable [Fintype k] {α : Type*} [Preorder α]

namespace IsValuationPair

variable (hR : IsValuationPair R)
include hR

/-- Hermite form: let `(A, R)` be a valuation pair (any `u, v` in `A` are `R`-multiples of
`u - e * (u - v)` for some idempotent `e` of `R`), and let `ι` embed `k` in `n`.
Then an `n × k` matrix `y` over `A` is `U_ι * D` with `U ∈ GL_n(R)` and `U_ι` its columns at `ι`.
Here `D` consists of the rows at `ι` of `U⁻¹ * y` and is block upper triangular for the given
column weight `wt : k → α`, where `α` is any preorder. The default weight is constant. -/
lemma hermite (ι : k ↪ n) (y : Matrix n k A)
    (wt : k → α := by exact fun _ ↦ (0 : ℕ)) :
    ∃ U ∈ intGL n R, ∃ D : Matrix k k A,
      -- (a) `D` is block triangular for the weight
      D.BlockTriangular wt ∧
      -- (b) `y` is the product of the columns `ι` of `U` with `D`
      y = U.val.submatrix id ι * D ∧
      -- (c) `D` consists of the rows `ι` of `U⁻¹ * y`
      U⁻¹.val.submatrix ι id * y = D := by
  obtain ⟨W, h_tri, hrows⟩ :=
    (isValuationPair_iff.mp hR).exists_blockTriangular_and_eq_zero_off_range y ι wt
  let U := W.map R.subtype
  have hU : U ∈ intGL n R := ⟨W, rfl⟩
  refine ⟨U⁻¹, inv_mem hU, (U.val * y).submatrix ι id, h_tri, ?_, rfl⟩
  -- Only the rows at `ι` of `U * y` contribute to the product.
  calc y = U⁻¹.val * (U.val * y) := by simp [← Matrix.mul_assoc]
    _ = U⁻¹.val.submatrix id ι * (U.val * y).submatrix ι id :=
      submatrix_mul_of_eq_zero_outside _ _ id ι id ι.injective fun a j i hi ↦ by
        change U⁻¹.val a i * (U.val * y) i j = 0
        rw [hrows i hi j, mul_zero]

/-- If (A, R) satisfies `New.IsValuationPair` (any u, v in A are R-multiples of u - e(u - v) for
some idempotent e of R) and the n × k matrix X over A has a left inverse, there is an invertible
b, block upper triangular for wt, such that X b has entries in R and a left inverse with entries
in R. -/
lemma exists_isPrimitiveMatrix_mul [DecidableEq k]
    {X : Matrix n k A} (hX : HasLeftInv X) (wt : k → α := by exact fun _ ↦ (0 : ℕ)) :
    ∃ b : GL k A, b.val.BlockTriangular wt ∧ IsPrimitiveMatrix R (X * b.val) := by
  -- Take the Hermite form of `X` with a zero block below it: `X = U₁₂ * D` for an integral `U`.
  -- `D` is invertible because `X` has a left inverse, so `X * D⁻¹ = U₁₂`; the zero block makes
  -- the lower left block of `U⁻¹` a left inverse of `U₁₂`.
  obtain ⟨L, _⟩ := hX
  -- Invert the change of basis in a total order refining the strict weight comparisons.
  obtain ⟨rank, -, hrank⟩ := TauCeti.exists_injective_nat_lt_of_apply_lt wt
  obtain ⟨U, hU, D, hD, (h_form : X.fromRows 0 = U.val.submatrix id Sum.inr * D),
    (h_inv : U⁻¹.val.submatrix Sum.inr id * X.fromRows 0 = D)⟩ :=
    hR.hermite .inr (X.fromRows 0) rank
  obtain rfl : X = U.val.toBlocks₁₂ * D :=
    ext fun i j ↦ by simpa [toBlocks₁₂, Matrix.mul_apply] using congrFun₂ h_form (.inl i) j
  obtain ⟨b, rfl⟩ : IsUnit D := .of_mul_eq_one_right (L * U.val.toBlocks₁₂) (by rwa [L.mul_assoc])
  obtain ⟨hU_int, hU_inv_int⟩ := mem_intGL.1 hU
  have h_inv_tri : b⁻¹.val.BlockTriangular rank := by
    simpa using blockTriangular_inv_of_blockTriangular hD
  refine ⟨b⁻¹, fun i j hij ↦ h_inv_tri (hrank j i hij),
    by simp [IsIntMatrix, toBlocks₁₂, hU_int], U⁻¹.val.toBlocks₂₁, fun i j ↦ hU_inv_int _ _, ?_⟩
  -- of the product in `h_inv` only the lower left block of `U⁻¹` meets a non-zero row
  have h_left : U⁻¹.val.toBlocks₂₁ * (U.val.toBlocks₁₂ * b.val) = b.val :=
    ext fun i j ↦ by simpa [toBlocks₂₁, Matrix.mul_apply] using congrFun₂ h_inv i j
  rw [← Matrix.mul_assoc, h_left, Units.mul_inv]

/-- Over a valuation pair, a matrix is primitive exactly when it has a left inverse over
the ambient ring and preserves and reflects integrality of column vectors. -/
lemma isPrimitiveMatrix_iff_mulVec_mem_intVectors [DecidableEq k] {P : Matrix n k A} :
    IsPrimitiveMatrix R P ↔
      HasLeftInv P ∧ ∀ c : k → A, P *ᵥ c ∈ intVectors R n ↔ c ∈ intVectors R k := by
  constructor
  · intro ⟨hP, L, hL, hLP⟩
    exact ⟨⟨L, hLP⟩, fun c ↦ ⟨fun h ↦ by simpa [hLP] using hL.mulVec h, hP.mulVec⟩⟩
  · intro ⟨h_inv, h_int⟩
    -- Make the columns primitive by a change of basis. Reflection of integrality makes that
    -- change of basis integral as well.
    obtain ⟨b, -, hPb_int : IsIntMatrix R (P * b.val), L, hL_int : IsIntMatrix R L,
      hLb : L * (P * b.val) = 1⟩ := hR.exists_isPrimitiveMatrix_mul h_inv (wt := fun _ ↦ (0 : ℕ))
    have hP : IsIntMatrix R P := fun i j ↦ by
      simpa using (h_int (Pi.single j 1)).2 (single_mem_intVectors j) i
    have hb : IsIntMatrix R b.val := fun i j ↦ by
      have h_col : P *ᵥ b.val.col j ∈ intVectors R n := fun row ↦ by
        simpa [← col_mul_eq_mulVec_col] using hPb_int row j
      exact (h_int (b.val.col j)).1 h_col i
    refine ⟨hP, b.val * L, hb.mul hL_int, ?_⟩
    calc b.val * L * P = b.val * (L * (P * b.val)) * b⁻¹.val := by simp [Matrix.mul_assoc]
      _ = 1 := by rw [hLb, Matrix.mul_one, Units.mul_inv]

omit [Fintype k] in
/-- Transposed Hermite form: if the subring R of A satisfies `New.IsValuationPair` (any u, v in A
are R-multiples of u - e(u - v) for some idempotent e of R), then for a k×n matrix M over A and an
injection ι: k → n, some V in GL_n(R) makes the columns of MV outside the image of ι vanish.

A weaker form of the Hermite normal form, without triangular shape, normalised pivots or
uniqueness. -/
lemma exists_mul_clear_cols (M : Matrix k n A) (ι : k ↪ n) :
    ∃ V ∈ intGL n R, ∀ a : k, ∀ j ∉ Set.range ι, (M * V.val) a j = 0 := by
  -- Clear the nonpivot rows of the transpose, then transpose back.
  obtain ⟨W, -, hzero⟩ :=
    (isValuationPair_iff.mp hR).exists_blockTriangular_and_eq_zero_off_range Mᵀ ι (fun _ ↦ (0 : ℕ))
  let U := W.map R.subtype
  have hU : U ∈ intGL n R := ⟨W, rfl⟩
  refine ⟨transposeGL U, (transposeGL_mem_intGL_iff U).2 hU, fun a j hj ↦ ?_⟩
  simpa [U, Matrix.mul_apply, mul_comm] using hzero j hj a

end IsValuationPair

end New

end Hermite

/-!
## Integral invertible matrices

Facts on matrices over a field `F` with a valuation `v` into an ordered group with zero, written
multiplicatively (`v x ≤ 1` on the integers `𝒪[F]`): a determinant test for membership in
`GL_n(𝒪[F])`.
-/

section ValuedMatrix

open Valued WithZero

/-- Let `F` be a ring with a valuation into an ordered group with zero. If every entry of `A`
has valuation at most `c` and every entry of `B` has valuation at most `d`, then every entry of
`A * B` has valuation at most `c * d`. -/
lemma New.v_matrix_mul_le {Γ₀ n F : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    [Ring F] [Valued F Γ₀] [Fintype n] {m l : Type*}
    {A : Matrix m n F} {B : Matrix n l F} {c d : Γ₀} (hA : ∀ (a : m) (b : n), v (A a b) ≤ c)
    (hB : ∀ (a : n) (b : l), v (B a b) ≤ d) (a : m) (b : l) :
    v ((A * B) a b) ≤ c * d :=
  v.map_sum_le fun i _ ↦ (map_mul v _ _).trans_le (mul_le_mul' (hA a i) (hB i b))

/-- Over a valued field `F`, an invertible matrix `g` lies in `GL_n(𝒪[F])` if and only if all its
entries have valuation at most `1` and `v(det g) = 1`. -/
lemma New.mem_intGL_iff_det {Γ₀ n F : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    [Field F] [Valued F Γ₀] [Fintype n] [DecidableEq n]
    {g : GL n F} :
    g ∈ intGL n 𝒪[F] ↔ (∀ a b : n, v (g a b) ≤ 1) ∧ v g.val.det = 1 := by
  have unit_iff (A : Matrix n n 𝒪[F]) : IsUnit A.det ↔ v (𝒪[F].subtype.mapMatrix A).det = 1 := by
    rw [← 𝒪[F].subtype.map_det]
    exact (Valuation.integer.integers v).isUnit_iff_valuation_eq_one
  refine ⟨?_, fun ⟨h_int, h_det⟩ ↦ ?_⟩
  · rintro ⟨u, rfl⟩
    exact ⟨fun a b ↦ (u a b).prop, (unit_iff u.val).1 ((Matrix.isUnit_iff_isUnit_det _).1 u.isUnit)⟩
  · let A : Matrix n n 𝒪[F] := fun a b ↦ ⟨g a b, h_int a b⟩
    exact ⟨.mk'' A ((unit_iff A).2 h_det), Units.ext rfl⟩

end ValuedMatrix
