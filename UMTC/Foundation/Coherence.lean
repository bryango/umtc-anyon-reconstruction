module

public import UMTC.Foundation.Data
import UMTC.Foundation.Support
import UMTC.Foundation.Entries
import UMTC.Foundation.Orthogonal
import UMTC.Foundation.Balance
import UMTC.Foundation.Exchange
import UMTC.Foundation.Dimension
import UMTC.Foundation.Twist
import UMTC.Foundation.Multiplicity
import UMTC.Foundation.Unitors
import UMTC.Foundation.Snake
import UMTC.Foundation.Moves
import UMTC.Foundation.Pentagon
import UMTC.Foundation.Hexagon
import UMTC.Foundation.Triangle

/-!
# Numerical coherence from categorical coherence

Take the matrix coefficients of the associator and braiding on the
generator. The categorical identities, restricted to their supported
fusion channels, give all the equations of a finite modular system.
-/

public section

noncomputable section

open scoped Classical

namespace UMTC.Foundation.Raw.Basis.Duality.Modular

variable {A : Raw} {B : A.Basis} {D : B.Duality} (M : D.Modular)
  (f : B.fusion.FM) (r : B.fusion.RM)

theorem data_S : (M.data f r).S = M.hopf := by
  funext a b
  exact (M.hopf_eq a b).symm

theorem modular : (M.data f r).Modular where
  vacuum a := by rw [M.data_S]; exact M.vacuum a
  columns x y := by rw [M.data_S]; exact M.columns x y
  unit_dim := D.unit_dim
  left_unit := B.left_mult

theorem moves (hf : B.fusion.FEntries f) (hr : B.fusion.REntries r)
    (hs : B.fusion.FSupports f) (ht : B.fusion.RSupports r) : (M.data f r).UnitaryMoves where
  braid := by rw [M.data_r f r ht]; exact B.orth.braid_unitary hr ht
  assoc_rows i j k l := by rw [M.data_f f r hs]; exact B.orth.assoc_rows hf hs i j k l
  assoc_cols i j k l := by rw [M.data_f f r hs]; exact B.orth.assoc_cols hf hs i j k l

theorem ribbon_laws (hr : B.fusion.REntries r) (ht : B.fusion.RSupports r) :
    (M.data f r).RibbonLaws (M.duality f r) where
  dual_dual := D.dual_dual
  dual_dim := D.dual_dim
  tensor_dim := D.tensor_dim
  twist_unit := M.twist_unit
  twist_dual := M.twist_dual
  twist_unitary := M.twist_unitary
  balance i j := by rw [M.data_r f r ht]; exact M.balance hr ht i j
  spin a := by rw [M.data_r f r ht]; exact M.spin hr a

theorem coherence (hf : B.fusion.FEntries f) (hr : B.fusion.REntries r)
    (hs : B.fusion.FSupports f) (ht : B.fusion.RSupports r) :
    (M.data f r).Coherence (M.duality f r) where
  modular := M.modular f r
  moves := M.moves f r hf hr hs ht
  ribbon := M.ribbon_laws f r hr ht
  right_unit := B.right_mult
  rigid := D.rigid_mult
  left := B.left_ch
  right := B.right_ch
  cup := D.cup_ch
  triangle a b i j hi hj := by
    subst a b
    rw [M.data_f f r hs]
    exact B.fusion.triangle B.orth f hf B.u B.left B.right B.left_global B.right_global B.u_iso i j
  snake a := by
    rw [M.data_f f r hs]
    exact D.snake hf a
  pentagon := by
    unfold UMTC.Data.Pentagon
    rw [M.data_f f r hs]
    exact B.fusion.pentagon B.orth f (B.orth.fExpands hf hs) hs
  hexagon := by
    unfold UMTC.Data.Hexagon
    rw [M.data_f f r hs, M.data_r f r ht]
    exact B.orth.hexagon (B.orth.fExpands hf hs) hs (B.orth.rExpands hr ht) ht
  hexagon_inv := by
    unfold UMTC.Data.Hexagon
    rw [M.data_f f r hs, M.data_r f r ht]
    exact B.orth.hexagon_inv (B.orth.fExpands hf hs) hs (B.orth.rInvExpands hr) ht

end UMTC.Foundation.Raw.Basis.Duality.Modular
