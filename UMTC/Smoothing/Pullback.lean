module

public import UMTC.Smoothing.Atlas

/-!
# Pulling back oriented chart compatibility

On the overlap of the two source charts the coordinate changes
agree locally with the corresponding coordinate changes in the target.
-/

@[expose] public section

noncomputable section

namespace UMTC.Smoothing

open UMTC.Filling Set
open scoped Topology

/-- Chart compatibility passes to any pair of charts which use the same
coordinates on their sources after applying a common map. -/
theorem Compatible.pullback {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {e f : OpenPartialHomeomorph Y Model3} (h : Compatible e f) (g : X → Y)
    {e' f' : OpenPartialHomeomorph X Model3}
    (he : MapsTo g e'.source e.source) (heq : EqOn e' (e ∘ g) e'.source)
    (hf : MapsTo g f'.source f.source) (hfq : EqOn f' (f ∘ g) f'.source) :
    Compatible e' f' := by
  intro x hx
  have hg : Good (f ∘ e.symm) (e' x) := by
    rw [heq hx.1]
    exact h (g x) ⟨he hx.1, hf hx.2⟩
  apply hg.congr
  have ho := (e'.open_source.inter f'.open_source).mem_nhds hx
  filter_upwards [(e'.tendsto_symm hx.1).eventually ho,
    e'.open_target.mem_nhds (e'.map_source hx.1)] with y hy ht
  have hy' : e.symm y = g (e'.symm y) := by
    have hxy : e (g (e'.symm y)) = y := (heq hy.1).symm.trans (e'.right_inv ht)
    exact (congrArg e.symm hxy.symm).trans (e.left_inv (he hy.1))
  exact (congrArg f hy').trans (hfq hy.2).symm

end UMTC.Smoothing
