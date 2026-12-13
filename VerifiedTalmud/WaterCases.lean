import VerifiedTalmud.Catalog

namespace Talmud.WaterCases
open Catalog

/- SOURCE: Avodah Zarah 12b:1–2.
MODELING: Limit the anonymous rule to the expressly listed sources and modes. Hand denotes one hand. No empirical or medical conclusions. -/

def listed (river : Prop) (pond : Prop) (mouth : Prop) (hand : Prop) := (river ∨ pond) ∧ (mouth ∨ hand)

theorem sourceSubstitution (mouth : Prop) (hand : Prop) : listed True False mouth hand ↔ listed False True mouth hand := by
  unfold listed at *
  grind

theorem missedCombinations (river : Prop) (pond : Prop) (mouth : Prop) (hand : Prop) : (river ↔ ¬pond) → (mouth ↔ ¬hand) → (listed river pond mouth hand ∧ ¬((river ∧ mouth) ∨ (pond ∧ hand)) ↔ (river ↔ hand)) := by
  unfold listed at *
  grind

end Talmud.WaterCases
