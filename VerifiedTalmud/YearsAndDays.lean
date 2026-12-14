import VerifiedTalmud.Catalog

namespace Talmud.YearsAndDays
open Catalog

/- SOURCE: Moed Katan 28a:11.
MODELING: Separate the two senses of escape in the dialogue. Years and days denote escaping each concern. Do not interpret either as an empirical prediction. -/

def occasion (p : Person) (years : Prop) := p=«rav-yosef-b-chiyya» ∧ years

def objection (p : Person) (years : Prop) (days : Prop) (complete : Prop) := p=abaye ∧ (complete ↔ years ∧ days)

theorem whatRemains (years : Prop) (days : Prop) (complete : Prop) : occasion «rav-yosef-b-chiyya» years → objection abaye years days complete → (complete ↔ days) := by
  unfold occasion objection at *
  grind

theorem partialCelebration (years : Prop) : occasion «rav-yosef-b-chiyya» years → objection abaye years True True ∧ objection abaye years False False := by
  unfold occasion objection at *
  grind

end Talmud.YearsAndDays
