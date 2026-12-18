import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.MorningAndEveningCheck
open Catalog

/- SOURCE: Niddah 4b:10–11.
MODELING: Shmuel's rationale via Rav Yehuda assigns clear morning and evening checks to the preceding night and day respectively. Clear means certified by this scheme alone. Contrast Rabba's deliberately provisional sensation explanation. -/

def certificate (p : Person) (morning : Prop) (evening : Prop) (nightClear : Prop) (dayClear : Prop) := p=«shmuel-(amora)» ∧ (nightClear ↔ morning) ∧ (dayClear ↔ evening)

def attribution10 : List String := ["אמר", "רבה", "מאי", "טעמייהו", "דרבנן", "אשה", "מרגשת", "בעצמה", "א\"ל", "אביי", "אם", "כן", "תהא", "דיה", "שעתה", "ורבה", "לחדודי", "לאביי", "הוא", "דבעי", "אלא", "מאי", "טעמייהו", "דרבנן"]
def attribution11 : List String := ["כי", "הא", "דאמר", "רב", "יהודה", "אמר", "שמואל", "חכמים", "תקנו", "להן", "לבנות", "ישראל", "שיהו", "בודקות", "עצמן", "שחרית", "וערבית", "שחרית", "להכשיר", "טהרות", "של", "לילה", "וערבית", "להכשיר", "טהרות", "של", "יום"]

def participant (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((attribution10.drop 1).take 1 = ["רבה"]) else
  if p = «abaye» then decide ((attribution10.drop 9).take 1 = ["אביי"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution11.drop 3).take 2 = ["רב", "יהודה"]) else
  false

theorem onePeriodCertified (morning : Prop) (evening : Prop) (nightClear : Prop) (dayClear : Prop) : (participant «rabbah-b-nachmani» = true ∧
     participant «abaye» = true ∧
     participant «rav-yehudah-b-yechezkel» = true) ∧
    (certificate «shmuel-(amora)» morning evening nightClear dayClear → ((nightClear ↔ ¬dayClear) ↔ (morning ↔ ¬evening))) := by
  refine ⟨by decide, ?_⟩
  unfold certificate at *
  grind

theorem missingMorning (evening : Prop) : (participant «rabbah-b-nachmani» = true ∧
     participant «abaye» = true ∧
     participant «rav-yehudah-b-yechezkel» = true) ∧
    (evening → certificate «shmuel-(amora)» True evening True True ∧ certificate «shmuel-(amora)» False evening False True) := by
  refine ⟨by decide, ?_⟩
  unfold certificate at *
  grind

end Talmud.MorningAndEveningCheck
