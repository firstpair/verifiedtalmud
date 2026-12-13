import VerifiedTalmud.Catalog

namespace Talmud.LiquidSources
open Catalog

/- SOURCE: Shabbat 14b:3–4.
MODELING: Distinguish grounds for decrees about food and vessels. Use the listed sources as candidates and assume exclusive origin where stated. -/

def decree (food : Prop) (creeper : Prop) (hands : Prop) := (food ∧ hands) ∨ (¬food ∧ creeper)

def scriptural (food : Prop) (creeper : Prop) (discharge : Prop) := (food ∧ creeper) ∨ (¬food ∧ discharge)

theorem switchingRecipient (food : Prop) (creeper : Prop) (hands : Prop) (discharge : Prop) : creeper → ¬hands → ¬discharge → (decree food creeper hands ↔ ¬food) ∧ (scriptural food creeper discharge ↔ food) := by
  unfold decree scriptural at *
  grind

theorem collisionDiagnosis (food : Prop) (creeper : Prop) (hands : Prop) (discharge : Prop) : decree food creeper hands ∧ scriptural food creeper discharge ↔ creeper ∧ ((food ∧ hands) ∨ (¬food ∧ discharge)) := by
  unfold decree scriptural at *
  grind

end Talmud.LiquidSources
