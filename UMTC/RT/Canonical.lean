module

public import UMTC.RT.Partition
public import UMTC.RT.Manifolds
public import UMTC.Topology.Choice

/-!
# Descent from ordinary surgery diagrams

A surgery sum descends to oriented diffeomorphism classes precisely
when it agrees on presentations of the same manifold. This gives the
classification for partition functions defined by the surgery sum itself.
-/

public section

namespace UMTC

variable {C D : UnitaryModularCategory} {Z : OrientedThreeManifold.{0} → ℂ}

/-- After choosing one smoothing for each diagram, the standard formula
can be checked just on those representatives. -/
theorem RTFormula.iff_chosen (m : Topology.MoiseUniqueness)
    (s : Filling.RelativeSmoothing) :
    RTFormula C Z ↔ ∀ b, Z (s.fill b) = C.braidRT b := by
  refine ⟨fun h b => h b (s.choose b), fun h b t => ?_⟩
  rw [Topology.surgeryClass_independent m b t (s.choose b)]
  exact h b

theorem SurgeryIndependence.formula (h : SurgeryIndependence C)
    (cover : BraidPresentation) : RTFormula C (C.Z cover) := by
  intro b s
  obtain ⟨t, ht⟩ := cover.braid_spec (b.surgeryClass s)
  exact h _ t b s ((ClosedThreeManifold.toClass_eq_iff _ _).mp ht)

theorem RTFormula.independence (h : RTFormula C Z) : SurgeryIndependence C := by
  intro b s d t hst
  rw [← h b s, ← h d t]
  exact congrArg Z ((ClosedThreeManifold.toClass_eq_iff _ _).mpr hst)

/-- The computed invariant is independent of the rule used to choose diagrams. -/
theorem RTFormula.eq_partition (h : RTFormula C Z) (cover : BraidPresentation) :
    Z = C.Z cover := by
  funext x
  obtain ⟨s, hs⟩ := cover.braid_spec x
  exact (congrArg Z hs).symm.trans (h _ s)

theorem surgeryIndependence_iff (cover : BraidPresentation) :
    SurgeryIndependence C ↔ ∃! Z, RTFormula C Z :=
  ⟨fun h => ⟨C.Z cover, h.formula cover, fun _ hZ => hZ.eq_partition cover⟩,
    fun ⟨_, h, _⟩ => h.independence⟩

/-- Classification of the partition functions constructed from surgery. -/
theorem partition_classification (cover : BraidPresentation)
    (hC : SurgeryIndependence C) (hD : SurgeryIndependence D) :
    C.Z cover = D.Z cover ↔ Nonempty (Ambient.RibbonEquivalence C.Carrier D.Carrier) := by
  rw [← rt_reconstruction cover (hC.formula cover) (hD.formula cover)]
  exact ⟨fun h M => congrFun h M.toClass, fun h => funext fun x => by
    obtain ⟨M, rfl⟩ := ClosedThreeManifold.toClass_surjective x
    exact h M⟩

end UMTC
