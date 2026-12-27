module

public import UMTC.Foundation.Normalization

/-!
# Fusion data extracted from the two change-of-basis matrices

The ambient space of the tensors is the full generator basis.
Its prescribed support selects each block.
-/

@[expose] public section

noncomputable section

open scoped Classical

namespace UMTC.Foundation.Raw.Basis.Duality.Modular

variable {A : Raw} {B : A.Basis} {D : B.Duality} (M : D.Modular)
  (f : B.fusion.FM) (r : B.fusion.RM)

/-- Fusion coordinates for given matrix coefficients on the generator. -/
abbrev data : UMTC.Data where
  Label := A.Label
  Index := A.Index
  labels := A.labels
  indices := A.indices
  nonempty := B.fusion.nonempty
  unit := A.unit
  channel := A.ch
  dim := D.dim
  dim_pos := D.dim_pos
  total := D.total
  total_pos := D.total_pos
  total_sq := D.total_sq
  twist := M.twist
  R := fun _ _ _ i j => r (i 0) (j 0)
  F := fun _ _ _ _ _ _ i j => f (i 0) (i 1) (j 0) (j 1)

abbrev duality : (M.data f r).Duality where
  dual := D.dual
  left := B.left
  right := B.right
  cup := D.cup

abbrev system (h : (M.data f r).Coherence (M.duality f r)) : UMTC.Category where
  toData := M.data f r
  duality := M.duality f r
  coherent := h

end UMTC.Foundation.Raw.Basis.Duality.Modular
