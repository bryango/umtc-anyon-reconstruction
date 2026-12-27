module

public import UMTC.Topology.BasicInputs
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting

/-!
# Winding numbers of a circle coordinate on the torus

After pulling a circle coordinate back to the universal cover of the torus,
its real lift changes by a constant integer under each lattice translation.
-/

public section

namespace UMTC.Topology

open UMTC.Embedding

private theorem integer_increment (F : ℝ × ℝ → ℝ) (hF : Continuous F) (v : ℝ × ℝ)
    (h : ∀ z, (F (z + v) : Loop) = (F z : Loop)) :
    ∃ m : ℤ, ∀ z, F (z + v) = F z + m := by
  let d (z : ℝ × ℝ) := F (z + v) - F z
  have hd : Continuous d := (hF.comp (continuous_id.add continuous_const)).sub hF
  have hz (z) : (d z : Loop) = 0 := by
    dsimp only [d]
    rw [AddCircle.coe_sub, h, sub_self]
  obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp (hz 0)
  refine ⟨m, fun z => ?_⟩
  have he := (AddCircle.isCoveringMap_coe (1 : ℝ)).const_of_comp hd
    (fun x y => (hz x).trans (hz y).symm) z 0
  rw [← sub_eq_iff_eq_add', show F (z + v) - F z = d 0 from he, ← hm,
    zsmul_eq_mul, mul_one]

/-- The two integer increments of a real lift along the standard torus cycles. -/
theorem torus_lift (f : Torus → Loop) (hf : Continuous f) :
    ∃ (F : ℝ × ℝ → ℝ) (m n : ℤ), Continuous F ∧
      (∀ z : ℝ × ℝ, (F z : Loop) = f ((z.1 : Loop), (z.2 : Loop))) ∧
      (∀ z, F (z + (1,0)) = F z + m) ∧ (∀ z, F (z + (0,1)) = F z + n) := by
  have hc := AddCircle.continuous_mk' (1 : ℝ)
  let g : C(ℝ × ℝ, Loop) := ⟨fun z => f ((z.1 : Loop), (z.2 : Loop)),
    hf.comp ((hc.comp continuous_fst).prodMk (hc.comp continuous_snd))⟩
  obtain ⟨t, ht⟩ := wrap_surjective (g 0)
  obtain ⟨F, ⟨_, hF⟩, _⟩ := (AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts
    g 0 t.val ht
  have he (z : ℝ × ℝ) : (F z : Loop) = f ((z.1 : Loop), (z.2 : Loop)) := congrFun hF z
  obtain ⟨m, hm⟩ := integer_increment F F.continuous (1,0) (fun z => by
    simp only [he, Prod.fst_add, Prod.snd_add, add_zero, AddCircle.coe_add_period])
  obtain ⟨n, hn⟩ := integer_increment F F.continuous (0,1) (fun z => by
    simp only [he, Prod.fst_add, Prod.snd_add, add_zero, AddCircle.coe_add_period])
  exact ⟨F, m, n, F.continuous, he, hm, hn⟩

end UMTC.Topology
