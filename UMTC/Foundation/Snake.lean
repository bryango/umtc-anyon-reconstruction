module

public import UMTC.Foundation.Rigidity
import UMTC.Foundation.Local
import Mathlib.Tactic.Ring

/-!
# The associator in the vacuum channel

Insert the two normalized vacuum splittings into the first zigzag identity.
The coefficient is the reciprocal of a quantum dimension times a phase.
Taking its squared modulus removes the phase, including on self-dual simples.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory MonoidalLinear TauCeti

namespace UMTC.Foundation.Raw.Basis.Duality

variable {A : Raw} {B : A.Basis} (D : B.Duality)

private theorem snake_scalar (a : A.Label) (z : ℂ)
    (hz : (B.v A.unit a a (B.left a) ≫ B.v a (D.dual a) A.unit (D.cup a) ▷ A.S a) ≫
      (α_ (A.S a) (A.S (D.dual a)) (A.S a)).hom ≫
      dagger (B.v a A.unit a (B.right a) ≫
        A.S a ◁ B.v (D.dual a) a A.unit (D.cup (D.dual a))) = z • 𝟙 (A.S a)) :
    D.phase a * D.d a * z = 1 := by
  have zig := congrArg (fun g => (λ_ (A.S a)).inv ≫ g ≫ (ρ_ (A.S a)).hom)
    (D.pairing a).evaluation_coevaluation'
  simp only [D.coev, D.ev, smul_whiskerRight, whiskerLeft_smul, Linear.smul_comp,
    Linear.comp_smul, comp_whiskerRight, whiskerLeft_comp, Category.assoc, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id] at zig
  simp only [B.left_v, B.right_v, dagger_comp, dagger_whiskerLeft, dagger_rightUnitor_inv,
    Category.assoc] at hz
  rw [hz, smul_smul, smul_smul] at zig
  have hs : (Real.sqrt (D.dim a) : ℂ) * (Real.sqrt (D.dim a) : ℂ) = D.d a := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (D.dim_pos a).le]
  rw [← hs]
  convert (B.schur a (𝟙 (A.S a))).unique zig.symm (one_smul ℂ _).symm using 1
  ring

private theorem snake_norm (a : A.Label) (z : ℂ) (hz : D.phase a * D.d a * z = 1) :
    z * star z * D.d a ^ 2 = 1 := by
  have hd : star (D.d a) = D.d a := by simp [d, Complex.star_def]
  calc
    _ = (D.phase a * star (D.phase a)) * (z * star z * D.d a ^ 2) := by
      rw [D.phase_unitary, one_mul]
    _ = (D.phase a * D.d a * z) * star (D.phase a * D.d a * z) := by
      rw [star_mul', star_mul', hd]
      ring
    _ = 1 := by rw [hz, star_one, one_mul]

/-- The phase of the chosen duality solution cancels in the vacuum norm. -/
theorem snake {f : B.fusion.FM} (hf : B.fusion.FEntries f) (a : A.Label) :
    let z := f (D.cup a) (B.left a) (D.cup (D.dual a)) (B.right a)
    z * star z * D.d a ^ 2 = 1 := by
  apply D.snake_norm
  apply D.snake_scalar
  exact B.localF hf a (D.dual a) a a A.unit A.unit (D.cup a) (B.left a) (D.cup (D.dual a))
    (B.right a) (D.cup_ch a) (B.left_ch a) (by rw [D.cup_ch, D.dual_dual]) (B.right_ch a)

end UMTC.Foundation.Raw.Basis.Duality
