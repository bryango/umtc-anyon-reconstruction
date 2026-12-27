module

public import UMTC.Surgery.Signature
import UMTC.Markov.Linking

/-!
# Signature under a linear change of charges

The same change of variables transports the positive subspaces of the
linking form and of its negative. The form may be degenerate.
-/

public section

namespace UMTC.Linking

/-- A linear equivalence of the charge spaces identifying the two forms
preserves their signature. -/
theorem signature_linearEquiv {A B : Type} (e : (A → ℝ) ≃ₗ[ℝ] (B → ℝ))
    (f : (A → ℝ) → ℝ) (g : (B → ℝ) → ℝ) (h : ∀ x, f x = g (e x)) :
    signature (fun _ => True) f = signature (fun _ => True) g := by
  unfold signature
  rw [Markov.index_transport e f g (fun x => (h x).symm),
    Markov.index_transport e (fun x => -f x) (fun y => -g y)
      (fun x => congrArg Neg.neg (h x).symm)]

end UMTC.Linking
