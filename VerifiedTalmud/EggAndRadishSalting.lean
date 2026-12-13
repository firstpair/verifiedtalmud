import VerifiedTalmud.Catalog

namespace Talmud.EggAndRadishSalting
open Catalog

/- SOURCE: Shabbat 108b:7.
MODELING: In a preparation involving these two foods, test whether any planned salting conflicts with the blanket teaching or the report from Abaye. Exclude dipping. -/

def broad (radish : Prop) (egg : Prop) := radish ∨ egg

def limited (p : Person) (radish : Prop) := p=abaye ∧ radish

theorem differentPreparation (radish : Prop) (egg : Prop) : broad radish egg ∧ ¬limited abaye radish ↔ egg ∧ ¬radish := by
  unfold broad limited at *
  grind

theorem combinationEffect (radish : Prop) : ¬(broad radish True ↔ broad radish False) ↔ ¬limited abaye radish := by
  unfold broad limited at *
  grind

end Talmud.EggAndRadishSalting
