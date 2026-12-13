import VerifiedTalmud.Catalog

namespace Talmud.FirstFruitMoments
open Catalog

/- SOURCE: Makkot 18b:9–11.
MODELING: Compare the two transmissions from Rabbi Yohanan, holding other requirements fixed and treating the stated events as completed. Do not combine them into a final ruling. -/

def placement (p : Person) (placed : Prop) := p=«rabbi-yochanan-b-napacha» ∧ placed

def timing (p : Person) (fit : Prop) (recited : Prop) (entered : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((fit ∧ recited) ∨ (¬fit ∧ entered))

theorem whenPlacementAloneDiffers (fit : Prop) (recited : Prop) (entered : Prop) (placed : Prop) : fit → (placement «rabbi-yochanan-b-napacha» placed ∧ ¬timing «rabbi-yochanan-b-napacha» fit recited entered ↔ placed ∧ ¬recited) := by
  unfold placement timing at *
  grind

theorem unfitFruit (fit : Prop) (recited : Prop) (entered : Prop) (placed : Prop) : ¬fit → (timing «rabbi-yochanan-b-napacha» fit recited entered ∧ ¬placement «rabbi-yochanan-b-napacha» placed ↔ entered ∧ ¬placed) := by
  unfold placement timing at *
  grind

end Talmud.FirstFruitMoments
