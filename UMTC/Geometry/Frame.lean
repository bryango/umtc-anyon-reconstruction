module

public import UMTC.Geometry.Planes

/-!
# A transverse direction along a polygonal arc

Choose a vector out of the plane containing the arc.
It completes the two independent directions of the arc to a frame.
-/

public section

namespace UMTC.Geometry

private theorem transverse_coeff_zero {P : AffineSubspace ℝ Point} {a y x : Point} {t : ℝ}
    (ha : a ∈ P) (hy : y ∉ P) (hx : x ∈ P.direction) (h : x + t • (y - a) = 0) :
    t = 0 := by
  by_contra ht
  have hm : y -ᵥ a ∈ P.direction := by
    apply (P.direction.smul_mem_iff ht).mp
    exact (eq_neg_of_add_eq_zero_right h).symm ▸ P.direction.neg_mem hx
  exact hy (by simpa only [vsub_vadd] using AffineSubspace.vadd_mem_of_mem_direction hm ha)

theorem exists_frame (e : Edge) (w : Point) (hne : e.1 ≠ e.2)
    (hw : w ∉ plane e.1 e.2 e.1) :
    ∃ d : Point, ∀ α β γ : ℝ, α • (w - e.1) + β • (e.2 - e.1) + γ • d = 0 →
      α = 0 ∧ β = 0 ∧ γ = 0 := by
  obtain ⟨z, hz⟩ := exists_off_planes {(e.1, w, e.2)}
  have hz' : z ∉ plane e.1 w e.2 := hz _ (Finset.mem_singleton_self _)
  refine ⟨z - e.1, ?_⟩
  intro α β γ h
  have hγ : γ = 0 := by
    have ha : e.1 ∈ plane e.1 w e.2 := mem_affineSpan ℝ (by simp)
    have hb : e.2 ∈ plane e.1 w e.2 := mem_affineSpan ℝ (by simp)
    have hc : w ∈ plane e.1 w e.2 := mem_affineSpan ℝ (by simp)
    exact transverse_coeff_zero ha hz'
      (Submodule.add_mem _ (Submodule.smul_mem _ α (AffineSubspace.vsub_mem_direction hc ha))
        (Submodule.smul_mem _ β (AffineSubspace.vsub_mem_direction hb ha))) h
  rw [hγ, zero_smul, add_zero, add_comm] at h
  have hα : α = 0 := by
    have ha : e.1 ∈ plane e.1 e.2 e.1 := mem_affineSpan ℝ (by simp)
    have hb : e.2 ∈ plane e.1 e.2 e.1 := mem_affineSpan ℝ (by simp)
    exact transverse_coeff_zero ha hw
      (Submodule.smul_mem _ β (AffineSubspace.vsub_mem_direction hb ha)) h
  rw [hα, zero_smul, add_zero] at h
  exact ⟨hα, (smul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hne.symm), hγ⟩

end UMTC.Geometry
