module

public import UMTC.Braid.Definitions
import UMTC.Compiler.Word

/-!
# Colors at an adjacent crossing

Adding a spectator on the right fixes its color.
A crossing at the end of the comb exchanges the last two colors.
-/

@[expose] public section

noncomputable section

namespace UMTC.Detection

variable {n : ℕ} {A : Type*}

def extend (g : Crossing n) : Crossing (n+1) :=
  ⟨g.left, g.right + 1, congrArg Nat.succ g.width, g.inverse⟩

def last (n : ℕ) (neg : Bool) : Crossing (n+2) := ⟨n, 0, rfl, neg⟩

theorem init_extend (g : Crossing n) (x : Fin (n+1) → A) :
    Fin.init (x ∘ (extend g).swap) = Fin.init x ∘ g.swap := by
  funext i
  exact congrArg x (Compiler.Word.perm_snoc_castSucc (.mk [g]) i)

theorem last_extend (g : Crossing n) (x : Fin (n+1) → A) :
    (x ∘ (extend g).swap) (Fin.last n) = x (Fin.last n) :=
  congrArg x (Compiler.Word.perm_snoc_last (.mk [g]))

theorem init_init_last (neg : Bool) (x : Fin (n+2) → A) :
    Fin.init (Fin.init (x ∘ (last n neg).swap)) = Fin.init (Fin.init x) := by
  funext i
  exact congrArg x (Compiler.Word.perm_last_castSucc_castSucc n neg i)

theorem init_last_last (neg : Bool) (x : Fin (n+2) → A) :
    Fin.init (x ∘ (last n neg).swap) (Fin.last n) = x (Fin.last (n+1)) :=
  congrArg x (Compiler.Word.perm_last_castSucc n neg)

theorem last_last (neg : Bool) (x : Fin (n+2) → A) :
    (x ∘ (last n neg).swap) (Fin.last (n+1)) = Fin.init x (Fin.last n) :=
  congrArg x (Compiler.Word.perm_last_last n neg)

end UMTC.Detection
