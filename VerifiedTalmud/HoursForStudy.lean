import VerifiedTalmud.Catalog

namespace Talmud.HoursForStudy
open Catalog

/- SOURCE: Jerusalem Talmud Sotah 9:15:6.
MODELING: Test the extension of Joshua’s empty-hour condition to a profession against Ishmael’s premise about learning a trade. No attribution of the challenged report on daughters. -/

def slot (p : Person) (daylight : Prop) (nighttime : Prop) (greek : Prop) := p=«rabbi-yehoshua-b-hananyah» ∧ (greek → ¬daylight ∧ ¬nighttime)

def objection (daylight : Prop) (nighttime : Prop) (craft : Prop) := craft → ¬daylight ∧ ¬nighttime

theorem demandingExtension (daylight : Prop) (nighttime : Prop) (craft : Prop) (greek : Prop) : slot «rabbi-yehoshua-b-hananyah» daylight nighttime greek → objection daylight nighttime craft → daylight ∨ nighttime → ¬craft ∧ ¬greek := by
  unfold slot objection at *
  grind

theorem distinguishingTrade (daylight : Prop) (nighttime : Prop) (craft : Prop) (greek : Prop) : craft → daylight ∨ nighttime → (slot «rabbi-yehoshua-b-hananyah» daylight nighttime greek ∧ ¬objection daylight nighttime craft ↔ ¬greek) := by
  unfold slot objection at *
  grind

end Talmud.HoursForStudy
