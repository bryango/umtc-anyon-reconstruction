module

public import UMTC.Presentation.Equivalence
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Unitary maps of fusion spaces

A single matrix on the sum of all fusion spaces determines a unitary
between each pair of corresponding channels, including channels of multiplicity zero.
-/

@[expose] public section

noncomputable section

namespace UMTC

open scoped Classical Matrix

/-- The chosen orthonormal basis of `Hom(c, a ⊗ b)` for `t = (a,b,c)`. -/
abbrev Data.FusionBasis (C : Data) (t : Channel C.Label) :=
  {i : C.Index // C.channel i = t}

/-- A fusion space in its orthonormal coordinates. -/
abbrev Data.FusionSpace (C : Data) (t : Channel C.Label) :=
  EuclideanSpace ℂ (C.FusionBasis t)

theorem Data.finrank_fusionSpace (C : Data) (t : Channel C.Label) :
    Module.finrank ℂ (C.FusionSpace t) = C.mult t :=
  finrank_euclideanSpace

namespace RibbonEquiv

variable {C B : Data} (E : RibbonEquiv C B) (t : Channel C.Label)

/-- The change of fusion basis `U`. Rows are indexed by splittings in `B`,
and columns by splittings in `C`. -/
def fusionMatrix : Matrix (B.FusionBasis (Channel.map E.label t)) (C.FusionBasis t) ℂ :=
  Matrix.of fun i j => E.entry i j

theorem entry_respects {i : B.Index} {j : C.Index} (h : E.entry i j ≠ 0) :
    B.channel i = Channel.map E.label (C.channel j) := by
  simpa only [Equiv.apply_symm_apply] using E.respects (E.basis.symm i) j h

private theorem sum_channel (f : C.Index → ℂ) (h : ∀ j, f j ≠ 0 → C.channel j = t) :
    ∑ j : C.FusionBasis t, f j = ∑ j, f j := by
  apply Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ _ (fun _ => rfl)
  intro j hj
  exact by_contra fun hn => hj ⟨⟨j, h j hn⟩, rfl⟩

theorem fusionMatrix_mul_conjTranspose :
    E.fusionMatrix t * (E.fusionMatrix t)ᴴ = 1 := by
  ext i k
  rw [Matrix.mul_apply, Matrix.one_apply]
  change ∑ j : C.FusionBasis t, E.entry i j * star (E.entry k j) = _
  rw [sum_channel t (fun j => E.entry i j * star (E.entry k j))]
  · simpa only [entry, Tensor.delta, E.basis.symm.injective.eq_iff, Subtype.val_inj] using
      E.unitary.1 (E.basis.symm i) (E.basis.symm k)
  · intro j hj
    have hinj : Function.Injective (Channel.map E.label) :=
      (E.label.prodCongr (E.label.prodCongr E.label)).injective
    exact hinj ((E.entry_respects (left_ne_zero_of_mul hj)).symm.trans i.property)

theorem conjTranspose_mul_fusionMatrix :
    (E.fusionMatrix t)ᴴ * E.fusionMatrix t = 1 := by
  ext i k
  rw [Matrix.mul_apply, Matrix.one_apply]
  change ∑ j : B.FusionBasis (Channel.map E.label t), star (E.entry j i) * E.entry j k = _
  rw [sum_channel (Channel.map E.label t) (fun j => star (E.entry j i) * E.entry j k)]
  · rw [← E.basis.sum_comp (fun j => star (E.entry j i) * E.entry j k)]
    simp only [entry, Equiv.symm_apply_apply, mul_comm (star _) _, E.unitary.2,
      Tensor.delta, Subtype.val_inj, eq_comm]
  · intro j hj
    rw [E.entry_respects (right_ne_zero_of_mul hj), k.property]

theorem toEuclideanLin_inverse {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {A : Matrix m n ℂ} {D : Matrix n m ℂ} (h : D * A = 1) (v : EuclideanSpace ℂ n) :
    D.toEuclideanLin (A.toEuclideanLin v) = v := by
  apply WithLp.ofLp_injective 2
  change D *ᵥ (A *ᵥ v.ofLp) = v.ofLp
  rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]

/-- A matrix with orthonormal rows and columns acts isometrically in both directions. -/
def isometryOfMatrix {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℂ) (hcol : Aᴴ * A = 1) (hrow : A * Aᴴ = 1) :
    EuclideanSpace ℂ n ≃ₗᵢ[ℂ] EuclideanSpace ℂ m where
  toLinearEquiv :=
    { A.toEuclideanLin with
      invFun := Aᴴ.toEuclideanLin
      left_inv := toEuclideanLin_inverse hcol
      right_inv := toEuclideanLin_inverse hrow }
  norm_map' := by
    apply (LinearMap.norm_map_iff_inner_map_map A.toEuclideanLin).mpr
    intro x y
    rw [← LinearMap.adjoint_inner_right,
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      toEuclideanLin_inverse hcol]

/-- Multiplication of a coordinate column by `U` in channel `t`. -/
def fusionIsometry : C.FusionSpace t ≃ₗᵢ[ℂ] B.FusionSpace (Channel.map E.label t) :=
  isometryOfMatrix (E.fusionMatrix t) (E.conjTranspose_mul_fusionMatrix t)
    (E.fusionMatrix_mul_conjTranspose t)

theorem fusionIsometry_apply (v : C.FusionSpace t) :
    (E.fusionIsometry t v).ofLp = E.fusionMatrix t *ᵥ v.ofLp := rfl

theorem fusionIsometry_symm_apply (v : B.FusionSpace (Channel.map E.label t)) :
    ((E.fusionIsometry t).symm v).ofLp = (E.fusionMatrix t)ᴴ *ᵥ v.ofLp := rfl

/-- The tensorator `J : Φ(a) ⊗ Φ(b) ⟶ Φ(a ⊗ b)` on the summand indexed by `Φ(c)`.
Its columns are the coefficients of the images of the splittings in `B`,
so its matrix in column coordinates is `Uᵀ`. -/
def tensorator : B.FusionSpace (Channel.map E.label t) ≃ₗᵢ[ℂ] C.FusionSpace t :=
  isometryOfMatrix (E.fusionMatrix t)ᵀ
    (by rw [Matrix.conjTranspose_transpose_eq_transpose_conjTranspose,
      ← Matrix.transpose_mul, E.fusionMatrix_mul_conjTranspose, Matrix.transpose_one])
    (by rw [Matrix.conjTranspose_transpose_eq_transpose_conjTranspose,
      ← Matrix.transpose_mul, E.conjTranspose_mul_fusionMatrix, Matrix.transpose_one])

theorem tensorator_apply (v : B.FusionSpace (Channel.map E.label t)) :
    (E.tensorator t v).ofLp = (E.fusionMatrix t)ᵀ *ᵥ v.ofLp := rfl

theorem tensorator_symm_apply (v : C.FusionSpace t) :
    ((E.tensorator t).symm v).ofLp = (E.fusionMatrix t)ᵀᴴ *ᵥ v.ofLp := rfl

/-- The image of a basis splitting `v'ᵢ` has coefficient `Uᵢⱼ` at `Φ(vⱼ)`. -/
theorem tensorator_single (i : B.FusionBasis (Channel.map E.label t)) (j : C.FusionBasis t) :
    E.tensorator t (EuclideanSpace.single i 1) j = E.entry i j := by
  change ((E.fusionMatrix t)ᵀ *ᵥ Pi.single i 1) j = _
  rw [Matrix.mulVec_single_one]
  rfl

theorem tensorator_basis (i : B.FusionBasis (Channel.map E.label t)) :
    E.tensorator t (EuclideanSpace.single i 1) =
      ∑ j : C.FusionBasis t, E.entry i j • EuclideanSpace.single j 1 := by
  ext j
  rw [E.tensorator_single]
  simp [Pi.single_apply]

end RibbonEquiv

end UMTC
