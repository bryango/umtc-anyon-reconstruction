module

public import UMTC.Probe.Gates
public import UMTC.Probe.Sandwich

/-!
# Transporting the test while preserving all spectators

A scalar action on the image of a given input persists after tensoring
with an arbitrary spectator and after conjugation by the exchange
of two spectator blocks.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti
open scoped Classical
open UMTC.Model

namespace UMTC.Circuit.Tree

variable {C : UMTC.Category} {B X Y B' X' Y' : Obj C}

private theorem smul_first (r : ℂ) (e : X ⟶ X') (f : Y ⟶ Y') :
    (r • e) ⊗ₘ f = r • (e ⊗ₘ f) := by
  rw [tensorHom_def, tensorHom_def, MonoidalLinear.smul_whiskerRight, Linear.smul_comp]

theorem probe_first (e : B ⟶ B') (f : X ⟶ X') (g : Y ⟶ Y') (p : B' ⊗ X' ⟶ B' ⊗ X') (u : ℂ)
    (h : (e ⊗ₘ f) ≫ p = u • (e ⊗ₘ f)) :
    (e ⊗ₘ f ⊗ₘ g) ≫ (α_ B' X' Y').inv ≫ (p ⊗ₘ 𝟙 Y') ≫ (α_ B' X' Y').hom =
      u • (e ⊗ₘ f ⊗ₘ g) := by
  rw [associator_inv_naturality_assoc, tensorHom_comp_tensorHom_assoc, Category.comp_id, h,
    smul_first, Linear.smul_comp, Linear.comp_smul, associator_naturality, Iso.inv_hom_id_assoc]

theorem probe_second (e : B ⟶ B') (f : X ⟶ X') (g : Y ⟶ Y') (p : B' ⊗ Y' ⊗ X' ⟶ B' ⊗ Y' ⊗ X')
    (u : ℂ) (h : (e ⊗ₘ g ⊗ₘ f) ≫ p = u • (e ⊗ₘ g ⊗ₘ f)) :
    (e ⊗ₘ f ⊗ₘ g) ≫ (𝟙 B' ⊗ₘ (β_ X' Y').hom) ≫ p ≫ (𝟙 B' ⊗ₘ (β_ X' Y').inv) =
      u • (e ⊗ₘ f ⊗ₘ g) := by
  have he : (e ⊗ₘ f ⊗ₘ g) ≫ (𝟙 B' ⊗ₘ (β_ X' Y').hom) =
      (𝟙 B ⊗ₘ (β_ X Y).hom) ≫ (e ⊗ₘ g ⊗ₘ f) := by
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp,
      BraidedCategory.braiding_naturality]
  rw [reassoc_of% he, ← Category.assoc (e ⊗ₘ g ⊗ₘ f) p, h, Linear.smul_comp,
    Linear.comp_smul, ← Category.assoc, ← he, Category.assoc, tensorHom_comp_tensorHom,
    Category.comp_id, Iso.hom_inv_id, id_tensorHom_id, Category.comp_id]

theorem probe_pair_action (e : B ⟶ B') (f : X ⟶ X') (g : Y ⟶ Y')
    (p : B' ⊗ X' ⟶ B' ⊗ X') (q : B' ⊗ Y' ⟶ B' ⊗ Y') (u v : ℂ)
    (hp : (e ⊗ₘ f) ≫ p = u • (e ⊗ₘ f))
    (hq : (e ⊗ₘ g) ≫ q = v • (e ⊗ₘ g)) :
    (e ⊗ₘ f ⊗ₘ g) ≫
      ((α_ B' X' Y').inv ≫ (p ⊗ₘ 𝟙 Y') ≫ (α_ B' X' Y').hom) ≫
      (𝟙 B' ⊗ₘ (β_ X' Y').hom) ≫
      ((α_ B' Y' X').inv ≫ (q ⊗ₘ 𝟙 X') ≫ (α_ B' Y' X').hom) ≫
      (𝟙 B' ⊗ₘ (β_ X' Y').inv) = (u * v) • (e ⊗ₘ f ⊗ₘ g) := by
  rw [← Category.assoc, probe_first e f g p u hp, Linear.smul_comp,
    probe_second e f g _ v (probe_first e g f q v hq), mul_smul]

end UMTC.Circuit.Tree
