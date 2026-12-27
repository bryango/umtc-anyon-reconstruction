module

public import UMTC.Calculus.Definitions
public import UMTC.Braid.Definitions
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# A braid on the sum of the simple objects

Tensoring copies of the generator simultaneously accommodates all strand
colors. Closing the braid with a projector at each input fixes the colors.
The empty comb is the tensor unit.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti
open scoped MonoidalCategory Classical

namespace UMTC.Model

variable {C : UMTC.Category} {n : ℕ}

def comb (C : UMTC.Category) : ℕ → Obj C
  | 0 => unitObj C
  | m + 1 => tensor (comb C m) (generator C)

/-- Read the n splitting indices on a basis vector of the left comb. -/
def spine (C : UMTC.Category) : (n : ℕ) → (comb C n).ι → Fin n → C.Index
  | 0, _ => Fin.elim0
  | m + 1, p =>
    let q : Pair (comb C m) (generator C) := p
    Fin.snoc (spine C m q.x) q.i

/-- Fix all incoming colors by orthogonal projection on the corresponding
summands of the generating object. -/
def colorMap (C : UMTC.Category) : (n : ℕ) → (Fin n → C.Label) → (comb C n ⟶ comb C n)
  | 0, _ => 𝟙 _
  | m + 1, x => tensorMap (colorMap C m (Fin.init x))
      (central (generator C) (fun a => Tensor.delta a (x (Fin.last m))))

def lastBraid (X : Obj C) :
    tensor (tensor X (generator C)) (generator C) ⟶
      tensor (tensor X (generator C)) (generator C) :=
  assocMap X (generator C) (generator C) ≫
    tensorMap (𝟙 X) (braidMap (generator C) (generator C)) ≫
    dagger (assocMap X (generator C) (generator C))

def signedBraid (X : Obj C) (neg : Bool) :
    tensor (tensor X (generator C)) (generator C) ⟶
      tensor (tensor X (generator C)) (generator C) :=
  if neg then dagger (lastBraid X) else lastBraid X

def surrounded (C : UMTC.Category) (l : ℕ) (neg : Bool) :
    (r : ℕ) → (comb C (l+2+r) ⟶ comb C (l+2+r))
  | 0 => signedBraid (comb C l) neg
  | r + 1 => tensorMap (surrounded C l neg r) (𝟙 (generator C))

def artin (C : UMTC.Category) (g : Crossing n) : comb C n ⟶ comb C n := by
  rcases g with ⟨l,r,rfl,b⟩
  exact surrounded C l b r

def braidMapWord (C : UMTC.Category) {n : ℕ} :
    List (Crossing n) → (comb C n ⟶ comb C n)
  | [] => 𝟙 _
  | g :: w => artin C g ≫ braidMapWord C w

/-- Endomorphisms on the comb are identified by their rows acting on every
function of the output path. This also rules out transitions to invalid paths. -/
def Realizes (C : UMTC.Category) {n : ℕ} (m : comb C n ⟶ comb C n)
    (K : Kernel C.Index n) : Prop :=
  ∀ (p : (comb C n).ι) (f : (Fin n → C.Index) → ℂ),
    (∑ j, K (spine C n p) j * f j) =
      ∑ q, entry m p q * f (spine C n q)

/-- Categorical evaluation of colored braid closure. -/
def closedBraid (C : UMTC.Category) {n : ℕ} (w : List (Crossing n)) (x : Fin n → C.Label) : ℂ :=
  qtrace (colorMap C n x ≫ braidMapWord C w)

/-- Kirby sum from closed braids in the ribbon category. -/
def surgeryBraid (C : UMTC.Category) (b : FramedBraid) : ℂ :=
  (C.D ^ (Fintype.card (Crossing.Cycle b.word) + 1))⁻¹ *
    ∑ x : Crossing.Cycle b.word → C.Label,
      (∏ k, C.d (x k) * C.twist (x k) ^ b.framing k) *
        closedBraid C b.word (x ∘ Crossing.cycle b.word)

end UMTC.Model
