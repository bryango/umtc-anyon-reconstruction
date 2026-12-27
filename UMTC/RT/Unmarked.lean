module

public import UMTC.RT.Moments
public import UMTC.RT.MarkedWeight
import UMTC.RT.DualObservations
import UMTC.RT.DualSum
import UMTC.BraidColor.Evaluation
import UMTC.Braid.Evaluation
import UMTC.Intrinsic.BraidMap

/-!
# An unmarked surgery for a sum of complete contractions

The two copies of each name specify a simple object and its dual.
Append a duality test for each pair before measuring the joint moment.
The new Kirby sum runs over just the original names, with positive
coefficients depending only on quantum dimensions.
-/

@[expose] public section

noncomputable section

namespace UMTC

open scoped Classical

variable {A : Type} [Fintype A]

/-- One duality constraint per name serves the whole list of links. -/
theorem MarkedLink.joint_dual_moment (r : List (MarkedLink (A ⊕ A)))
    (hr : ∀ M ∈ r, ∀ k, M.link.framing k = M.braid.blackboard k) :
    ∃ b : FramedBraid, ∀ C : Category, C.toData.braidSum b =
      C.D⁻¹ * ∑ ρ : A → C.Label, (∏ a, C.D * C.d (ρ a) ^ 2) *
        (r.map (fun L => L.observe C (Sum.elim ρ (C.duality.dual ∘ ρ)))).prod := by
  obtain ⟨l, hl, h⟩ := dual_constraints A
  have hf : ∀ M ∈ l ++ r, ∀ k, M.link.framing k = M.braid.blackboard k := by
    intro M hM
    exact (List.mem_append.mp hM).elim (hl M) (hr M)
  obtain ⟨b, hb⟩ := moment (l ++ r) hf
  refine ⟨b, fun C => ?_⟩
  rw [hb]
  simp only [List.map_append, List.prod_append, h]
  have aux := C.sum_dual_weights (fun x => (r.map (fun L => L.observe C x)).prod)
  refine congrArg (C.D⁻¹ * ·) (Eq.trans ?_ aux)
  exact Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) fun _ _ => rfl

/-- An ordinary Kirby sum for the marked values with all dualities imposed. -/
theorem MarkedLink.dual_moment (L : MarkedLink (A ⊕ A))
    (hL : ∀ k, L.link.framing k = L.braid.blackboard k) :
    ∃ b : FramedBraid, ∀ C : Category, C.toData.braidSum b =
      C.D⁻¹ * ∑ ρ : A → C.Label, (L.observationScale C ρ : ℂ) *
        L.value C (Sum.elim ρ (C.duality.dual ∘ ρ)) := by
  obtain ⟨b, hb⟩ := joint_dual_moment [L] (by simpa)
  refine ⟨b, fun C => ?_⟩
  rw [hb]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  exact congrArg (C.D⁻¹ * ·) (Finset.sum_congr rfl fun ρ _ => L.observe_dual C ρ)

variable {n : ℕ} (w : Fin n → Block.Signed A) (p : Wiring.Out w ≃ Wiring.In w)

namespace ContractionLink

variable (R : ContractionLink w p)

/-- The complete coefficient including the duality and marking factors. -/
def factor (C : Category) (ρ : A → C.Label) : ℝ :=
  R.link.observationScale C ρ * R.scale C ρ

theorem factor_pos (C : Category) (ρ : A → C.Label) : 0 < R.factor w p C ρ :=
  mul_pos (R.link.observationScale_pos C ρ) (R.positive C ρ)

theorem factor_eq {B E : Category} {σ : A → B.Label} {τ : A → E.Label}
    (hD : B.D = E.D) (hd : ∀ a, B.d (σ a) = E.d (τ a)) :
    R.factor w p B σ = R.factor w p E τ :=
  congrArg₂ (· * ·) (R.link.observationScale_eq hD hd) (R.scale_eq hD hd)

end ContractionLink

/-- A single unmarked, geometrically realized braid for the weighted sum
of a complete contraction over all colorings. -/
theorem unmarked_contraction :
    ∃ (b : FramedBraid) (W : ∀ C : Category, (A → C.Label) → ℝ),
      Nonempty b.Surgery ∧
      (∀ C ρ, 0 < W C ρ) ∧
      (∀ {C B : Category} {ρ : A → C.Label} {σ : A → B.Label},
        C.D = B.D → (∀ a, C.d (ρ a) = B.d (σ a)) → W C ρ = W B σ) ∧
      ∀ C : Category, C.toData.braidSum b =
        C.D⁻¹ * ∑ ρ : A → C.Label, (W C ρ : ℂ) *
          (Block.sig A).signed.contract ((Block.sig A).double (C.tensors ρ)) w p := by
  let R := positive_contraction_link w p
  obtain ⟨b, hb⟩ := R.link.dual_moment R.blackboard
  refine ⟨b, R.factor w p, ⟨b.surgery⟩, R.factor_pos w p,
    fun hD hd => R.factor_eq w p hD hd, fun C => ?_⟩
  rw [hb]
  refine congrArg (C.D⁻¹ * ·) (Finset.sum_congr rfl fun ρ _ => ?_)
  rw [R.evaluate, ContractionLink.factor, Complex.ofReal_mul, mul_assoc]

/-- The same closed connected oriented manifold works for every theory.
Its signature correction is computed from this unmarked braid alone. -/
theorem unmarked_contraction_surgery :
    ∃ (b : FramedBraid) (s : b.Surgery) (W : ∀ C : Category, (A → C.Label) → ℝ),
      (∀ C ρ, 0 < W C ρ) ∧
      (∀ {C B : Category} {ρ : A → C.Label} {σ : A → B.Label},
        C.D = B.D → (∀ a, C.d (ρ a) = B.d (σ a)) → W C ρ = W B σ) ∧
      ∀ (C : UnitaryModularCategory) (Z : OrientedThreeManifold.{0} → ℂ), RTFormula C Z →
        Z (b.surgeryClass s.smoothing) =
          (C.anomaly ^ b.linkingSignature)⁻¹ * (C.D⁻¹ *
            ∑ ρ : A → C.Label, (W C.presentation.system ρ : ℂ) *
              (Block.sig A).signed.contract
                ((Block.sig A).double (C.presentation.system.tensors ρ)) w p) := by
  obtain ⟨b, W, ⟨s⟩, hp, hw, hb⟩ := unmarked_contraction w p
  refine ⟨b, s, W, hp, hw, fun C Z hZ => ?_⟩
  rw [hZ, UnitaryModularCategory.braidRT, ← C.surgeryBraid_eq_coloredSurgery,
    C.surgeryBraid_eq, C.presentation.surgeryBraid_eq, Model.surgeryBraid_eq,
    C.total_in_coordinates, hb]
  rfl

end UMTC
