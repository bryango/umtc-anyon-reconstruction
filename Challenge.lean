import UMTC.Topology.BasicInputs
import UMTC.RT.Library
import UMTC.Filling.Surgery
import UMTC.Foundation.Conditions
import UMTC.Ambient.Presentation
import UMTC.Kirby.Moves
import UMTC.RT.Partition
import UMTC.RT.Observation
import UMTC.Topology.Statement
import UMTC.Surgery.Network

namespace UMTC

/-- Realization of a complete contraction by a single ordinary framed link.
The additional names are for dual strands. The proportionality factor is
nonzero and depends only on the indicated dimensions. -/
theorem realize_contraction {A : Type} {n : ℕ}
    (w : Fin n → Block.Signed A) (p : Wiring.Out w ≃ Wiring.In w) :
    ∃ (L : MarkedLink (A ⊕ A)) (W : ∀ C : Category, (A → C.Label) → ℂ),
      Nonempty L.braid.Surgery ∧
      (∀ k, L.link.framing k = L.braid.blackboard k) ∧
      (∀ C ρ, W C ρ ≠ 0) ∧
      (∀ {C B : Category} {ρ : A → C.Label} {σ : A → B.Label},
        C.D = B.D → (∀ a, C.d (ρ a) = B.d (σ a)) → W C ρ = W B σ) ∧
      ∀ (C : Category) (ρ : A → C.Label),
        L.value C (Sum.elim ρ (C.duality.dual ∘ ρ)) =
          W C ρ * (Block.sig A).signed.contract ((Block.sig A).double (C.tensors ρ)) w p := by
  sorry

open scoped Classical in
/-- A single unmarked surgery realizes the sum of a complete contraction
over its colorings, with a positive coefficient determined by dimensions. -/
theorem realize_unmarked_contraction {A : Type} [Fintype A] {n : ℕ}
    (w : Fin n → Block.Signed A) (p : Wiring.Out w ≃ Wiring.In w) :
    ∃ (b : FramedBraid) (W : ∀ C : Category, (A → C.Label) → ℝ),
      Nonempty b.Surgery ∧
      (∀ C ρ, 0 < W C ρ) ∧
      (∀ {C B : Category} {ρ : A → C.Label} {σ : A → B.Label},
        C.D = B.D → (∀ a, C.d (ρ a) = B.d (σ a)) → W C ρ = W B σ) ∧
      ∀ C : Category, C.toData.braidSum b =
        C.D⁻¹ * ∑ ρ : A → C.Label, (W C ρ : ℂ) *
          (Block.sig A).signed.contract ((Block.sig A).double (C.tensors ρ)) w p :=
  sorry

/-- One unmarked surgery measures the joint moment of any finite
list of the blackboard-framed links used for contractions. -/
theorem realize_link_moment {A : Type} [Fintype A] (l : List (MarkedLink A))
    (h : ∀ L ∈ l, ∀ k, L.link.framing k = L.braid.blackboard k) :
    ∃ (b : FramedBraid) (s : b.Surgery), ∀ (C : UnitaryModularCategory)
        (Z : OrientedThreeManifold.{0} → ℂ), RTFormula C Z →
      Z (b.surgeryClass s.smoothing) =
        (C.anomaly ^ b.linkingSignature)⁻¹ * (C.D⁻¹ * C.jointMoment l) := by
  sorry

/-- Unconditional classification by ordinary oriented framed braid surgery. -/
theorem braid_iff (C : UnitaryModularCategory) (D : UnitaryModularCategory) :
    (∀ b : FramedBraid, C.braidRT b = D.braidRT b) ↔
    Nonempty (Ambient.RibbonEquivalence C.Carrier D.Carrier) := by
  sorry

/-- Diagrams with all framing supplied by their crossings already suffice. -/
theorem blackboard_iff (C : UnitaryModularCategory) (D : UnitaryModularCategory) :
    (∀ (n : ℕ) (w : List (Crossing n)), C.braidRT ⟨n,w,0⟩ = D.braidRT ⟨n,w,0⟩) ↔
    Nonempty (Ambient.RibbonEquivalence C.Carrier D.Carrier) := by
  sorry

/-- Invariance under any finite chain of Artin, Markov and Kirby moves. -/
theorem kirby_invariant (C : UnitaryModularCategory) {b d : FramedBraid}
    (h : Kirby.Equivalent b d) : C.braidRT b = C.braidRT d := by
  sorry

/-- Every closed connected oriented three-manifold has a framed braid
presentation. Alexander's theorem applies only to the core circles. -/
theorem present_by_braids (lw : Topology.LickorishWallace) (alex : Topology.Alexander)
    (tubes : Topology.TubularUniqueness) (iso : Topology.TorusIsotopy)
    (unique : Topology.MoiseUniqueness) : BraidPresentation :=
  sorry

/-- The RT invariant of closed connected oriented three-manifolds determines
the unitary modular tensor category up to unitary ribbon equivalence. -/
theorem rt_iff (lw : Topology.LickorishWallace)
    (alex : Topology.FramedAlexander) (unique : Topology.MoiseUniqueness)
    (C : UnitaryModularCategory) (D : UnitaryModularCategory)
    (ZC ZD : OrientedThreeManifold.{0} → ℂ)
    (hC : RTFormula C ZC) (hD : RTFormula D ZD) :
    (∀ M : ClosedThreeManifold.{0}, ZC M.toClass = ZD M.toClass) ↔
    Nonempty (Ambient.RibbonEquivalence C.Carrier D.Carrier) := by
  sorry

/-- The same result for the partition functions defined by surgery,
using only topological hypotheses on the presentations. -/
theorem surgery_partition_iff (cover : BraidPresentation) (moves : Kirby.Complete)
    (C : UnitaryModularCategory) (D : UnitaryModularCategory) :
    C.Z cover = D.Z cover ↔ Nonempty (Ambient.RibbonEquivalence C.Carrier D.Carrier) := by
  sorry

end UMTC

open CategoryTheory MonoidalCategory TauCeti
open scoped Classical

namespace UMTC

attribute [local instance] pivotalOfBalanced sphericalCategory_pivotalOfBalanced

universe u v

variable (C : Type u) [CategoryTheory.Category.{v} C] [Abelian C] [Linear ℂ C]
    [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)]
    [IsFiniteSemisimpleCategory C] [Fintype (SimpleClasses C)]
    [DaggerCategory C] [DaggerPreadditive C] [DaggerLinear ℂ C]
    [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
    [DaggerMonoidalCategory C] [BraidedCategory C] [RigidCategory C]
    [BalancedCategory C] [RibbonCategory C] [Simple (𝟙_ C)]
    (hb : ∀ X Y : C, IsUnitary (β_ X Y).hom)
    (ht : ∀ X : C, IsUnitary (BalancedCategory.twist.hom.app X))
    (hd : Foundation.Library.PositiveDimensions C)
    (hS : (sMatrix ℂ C).det ≠ 0)

include hb ht hd hS in
/-- The fusion coordinates satisfy the associativity, braiding, unit
and twist diagrams for the original categorical structure on `C`. -/
theorem fusion_coordinates :
    ∃ (system : UMTC.Category) (B : Ambient.Bases system C), B.frame.Laws := by
  sorry

universe u₂ v₂

variable (D : Type u₂) [CategoryTheory.Category.{v₂} D] [Abelian D] [Linear ℂ D]
    [∀ X Y : D, FiniteDimensional ℂ (X ⟶ Y)]
    [IsFiniteSemisimpleCategory D] [Fintype (SimpleClasses D)]
    [DaggerCategory D] [DaggerPreadditive D] [DaggerLinear ℂ D]
    [∀ X Y : D, Norm (X ⟶ Y)] [CStarCategory D]
    [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear ℂ D]
    [DaggerMonoidalCategory D] [BraidedCategory D] [RigidCategory D]
    [BalancedCategory D] [RibbonCategory D] [Simple (𝟙_ D)]
    (hbD : ∀ X Y : D, IsUnitary (β_ X Y).hom)
    (htD : ∀ X : D, IsUnitary (BalancedCategory.twist.hom.app X))
    (hdD : Foundation.Library.PositiveDimensions D)
    (hSD : (sMatrix ℂ D).det ≠ 0)

include hb ht hd hS hbD htD hdD hSD

/-- The surgery sums use one representative of every simple isomorphism
class and the ribbon trace in each of the two given C*-categories. -/
theorem braid_iff_ofCStar :
    (∀ b : FramedBraid, Foundation.Library.braidRT C b = Foundation.Library.braidRT D b) ↔
    Nonempty (Ambient.RibbonEquivalence C D) := by
  sorry

/-- The reconstruction direction only requires the ordinary surgery formula
on the two given ribbon categories. -/
theorem rt_reconstruct_ofCStar (ZC ZD : OrientedThreeManifold.{0} → ℂ)
    (hC : Foundation.Library.RTFormula C ZC) (hD : Foundation.Library.RTFormula D ZD)
    (heq : ∀ M : ClosedThreeManifold.{0}, ZC M.toClass = ZD M.toClass) :
    Nonempty (Ambient.RibbonEquivalence C D) :=
  sorry

/-- Classification directly on finite semisimple ribbon C*-categories.
The surgery formula uses only their original categorical structures. -/
theorem rt_iff_ofCStar (lw : Topology.LickorishWallace)
    (alex : Topology.Alexander) (tubes : Topology.TubularUniqueness)
    (iso : Topology.TorusIsotopy) (unique : Topology.MoiseUniqueness)
    (ZC ZD : OrientedThreeManifold.{0} → ℂ)
    (hC : Foundation.Library.RTFormula C ZC) (hD : Foundation.Library.RTFormula D ZD) :
    (∀ M : ClosedThreeManifold.{0}, ZC M.toClass = ZD M.toClass) ↔
    Nonempty (Ambient.RibbonEquivalence C D) := by
  sorry

end UMTC
