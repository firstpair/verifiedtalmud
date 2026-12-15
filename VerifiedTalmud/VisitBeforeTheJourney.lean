import VerifiedTalmud.Catalog
/-! 62b:17–18. A wife desires her husband when he departs; the additional derivation obliges him only when the journey falls near her expected period. The first flag says he departs, the second that it is near her period. Rava fixes “near” as one onah; the duty holds for an optional trip, but one leaving for a mitzva is preoccupied and exempt. The first flag says the trip is optional, the second that it is near her period. -/
namespace Talmud.VisitBeforeTheJourney
open Catalog

def paragraph17 : List String := ["הא", "מהכא", "נפקא", "מהתם", "נפקא", "ואל", "אישך", "תשוקתך", "מלמד", "שהאשה", "משתוקקת", "על", "בעלה", "בשעה", "שהוא", "יוצא", "לדרך", "א\"ר", "יוסף", "לא", "נצרכה", "אלא", "סמוך", "לווסתה"]
def paragraph18 : List String := ["וכמה", "אמר", "רבא", "עונה", "והני", "מילי", "לדבר", "הרשות", "אבל", "לדבר", "מצוה", "מיטרידי"]

def words : List String := paragraph17 ++ paragraph18
abbrev mustVisit (departing nearPeriod : Bool) : Bool := departing && nearPeriod
abbrev visitDuty (optionalTrip nearPeriod : Bool) : Bool := optionalTrip && nearPeriod

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 17).take 2 = ["א\"ר", "יוסף"]) else
  if p = «rava» then decide ((words.drop 25).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rava» = true ∧
     (words.drop 19).take 5 = ["לא", "נצרכה", "אלא", "סמוך", "לווסתה"]) ∧
    (mustVisit true true = true ∧ mustVisit d false = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (n : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rava» = true ∧
     (words.drop 28).take 8 = ["והני", "מילי", "לדבר", "הרשות", "אבל", "לדבר", "מצוה", "מיטרידי"]) ∧
    (visitDuty true true = true ∧ visitDuty false n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.VisitBeforeTheJourney
