module

public import UMTC.Foundation.LawEntries
import UMTC.Foundation.Local
import UMTC.Foundation.Support

/-!
# The braiding in the extracted fusion bases

On each pair of simple strands, the matrix of the braiding is obtained
by compression with the source and target splittings. The same matrix
acts on both presentations of the tensor product.
-/

public section

open CategoryTheory MonoidalCategory TauCeti
open UMTC.Model

namespace UMTC.Foundation.Raw.Basis.Duality.Modular

variable {A : Raw} {B : A.Basis} {D : B.Duality} (M : D.Modular)
  (f : B.fusion.FM) (r : B.fusion.RM) (h : (M.data f r).Coherence (M.duality f r))

local notation "C" => M.system f r h
local notation "P" => M.bases f r h

theorem law_braid (hr : B.fusion.REntries r) (ht : B.fusion.RSupports r) (a b : A.Label) :
    (P).frame.μ a b ≫ (P).frame.F.map (β_ (simple C a) (simple C b)).hom =
      (β_ ((P).frame.F.obj (simple C a)) ((P).frame.F.obj (simple C b))).hom ≫ (P).frame.μ b a := by
  refine M.law_of_entries f r h
    (X := tensor (simple C a) (simple C b)) (Y := tensor (simple C b) (simple C a))
    ((P).μ a b) ((P).μ b a) (braidMap _ _) (β_ (A.S a) (A.S b)).hom
    ((P).μ_unitary a b) ((P).μ_unitary b a) (fun p d => B.v a b d p.i) (fun q d => B.v b a d q.i)
    (M.v_mu f r h a b) (M.v_mu f r h b a) ?_
  intro p q e
  have hp : A.ch p.i = (a,b,A.c p.i) := Prod.ext p.left (Prod.ext p.right rfl)
  have hq : A.ch q.i = (b,a,A.c p.i) := Prod.ext q.left (Prod.ext q.right e.symm)
  rw [entry_braidMap, ite_eq_left ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩]
  change _ = (M.data f r).r p.i q.i • 𝟙 _
  rw [M.data_r f r ht]
  exact B.localR hr a b (A.c p.i) p.i q.i hp hq

end UMTC.Foundation.Raw.Basis.Duality.Modular
