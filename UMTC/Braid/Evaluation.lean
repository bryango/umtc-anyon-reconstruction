module

public import UMTC.Braid.Comb
import UMTC.Braid.Adjacent
import UMTC.Braid.ColorMap
import UMTC.Braid.Slices
import UMTC.Braid.Spectator
import UMTC.Braid.Weighted

/-!
# Computing braid closure by fusion paths

Read a braid word in the ribbon category on the left-associated tensor
power of the sum of simple objects, with a color projector at each input.
Every generator agrees with the local recoupling matrix.
Taking the quantum trace yields the padded path formula for any braid word.
-/

public section

open CategoryTheory
open scoped Classical

namespace UMTC.Model

variable (C : UMTC.Category) {n : ℕ}

private theorem pair_eta {I : Type} (u : Fin 2 → I) : ![u 0,u 1] = u := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  rw [Subsingleton.elim j 0]; rfl

private theorem realizes_last (n : ℕ) (neg : Bool) :
    Realizes C (n := n+2) (signedBraid (comb C n) neg)
      (C.crossingOp ⟨n,0,rfl,neg⟩) := by
  intro p f
  change Pair (tensor (comb C n) (generator C)) (generator C) at p
  rw [C.crossing_last, spine_last p, sum_last]
  have h := signedBraid_row (comb C n) neg p (fun x i j =>
    f (Fin.append (spine C n x) ![i,j]))
  simp only [pair_eta] at h
  rw [h]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [spine_last (C := C) (n := n) q]
  rfl

private theorem realizes_surrounded (l : ℕ) (neg : Bool) (r : ℕ) :
    Realizes C (surrounded C l neg r) (C.crossingOp ⟨l,r,rfl,neg⟩) := by
  induction r with
  | zero => exact realizes_last C l neg
  | succ r ih =>
    have h := ih.spectator
    have he := funext fun i => funext fun j => C.crossing_succ l r neg i j
    rw [he]
    exact h

theorem realizes_artin (g : Crossing n) :
    Realizes C (artin C g) (C.crossingOp g) := by
  rcases g with ⟨l,r,rfl,b⟩
  exact realizes_surrounded C l b r

theorem realizes_word (w : List (Crossing n)) :
    Realizes C (braidMapWord C w) (C.wordOp w) := by
  induction w with
  | nil => exact realizes_id C n
  | cons g w h => exact (realizes_artin C g).comp h

theorem word_entry (w : List (Crossing n)) (p q : (comb C n).ι) :
    entry (braidMapWord C w) p q = C.wordOp w (spine C n p) (spine C n q) := by
  have h := realizes_word C w p (fun t => if t = spine C n q then 1 else 0)
  simpa [mul_ite, (spine_injective C n).eq_iff] using h.symm

theorem closedBraid_eq (w : List (Crossing n)) (x : Fin n → C.Label) :
    closedBraid C w x = C.braidTrace w x := by
  rw [closedBraid, trace_colorMap, braidTrace_spine]
  simp only [word_entry]

theorem surgeryBraid_eq (b : FramedBraid) :
    surgeryBraid C b = C.braidSum b := by
  simp only [surgeryBraid, Data.braidSum, closedBraid_eq]

end UMTC.Model
