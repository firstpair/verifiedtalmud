import VerifiedTalmud.Catalog

namespace Talmud.MorningAndEveningCheck
open Catalog

/- SOURCE: Niddah 4b:10–11.
MODELING: Shmuel's rationale via Rav Yehuda assigns clear morning and evening checks to the preceding night and day respectively. Clear means certified by this scheme alone. Contrast Rabba's deliberately provisional sensation explanation. -/

def certificate (p : Person) (morning : Prop) (evening : Prop) (nightClear : Prop) (dayClear : Prop) := p=«shmuel-(amora)» ∧ (nightClear ↔ morning) ∧ (dayClear ↔ evening)

theorem onePeriodCertified (morning : Prop) (evening : Prop) (nightClear : Prop) (dayClear : Prop) : certificate «shmuel-(amora)» morning evening nightClear dayClear → ((nightClear ↔ ¬dayClear) ↔ (morning ↔ ¬evening)) := by
  unfold certificate at *
  grind

theorem missingMorning (evening : Prop) : evening → certificate «shmuel-(amora)» True evening True True ∧ certificate «shmuel-(amora)» False evening False True := by
  unfold certificate at *
  grind

end Talmud.MorningAndEveningCheck
