import VerifiedTalmud.Catalog
/-! 36b:10–12. The first flag marks the bailee bringing the animal up, the second that he held it but it overpowered him and climbed or fell. Rami bar Ḥama’s objection is answered this way. The first flag marks natural death, the second a fall. Rami bar Ḥama asks why the owner cannot blame the mountain air. -/
namespace Talmud.TheMountainAirKilledHer
open Catalog

def paragraph10 : List String := ["מתיב", "רמי", "בר", "חמא", "העלה", "לראשי", "צוקין", "ונפלה", "אין", "זה", "אונס", "וחייב", "הא", "מתה", "כדרכה", "הרי", "זה", "אונס", "ופטור", "ואמאי", "לימא", "ליה", "אוירא", "דהר", "קטלה", "אי", "נמי", "אובצנא", "דהר", "קטלה"]
def paragraph11 : List String := ["הכא", "במאי", "עסקינן", "שהעלה", "למרעה", "שמן", "וטוב", "אי", "הכי", "נפלה", "נמי", "שהיה", "לו", "לתוקפה", "ולא", "תקפה"]
def paragraph12 : List String := ["אי", "הכי", "אימא", "רישא", "עלתה", "לראשי", "צוקין", "ונפלה", "הרי", "זה", "אונס", "איבעי", "ליה", "למיתקפה", "לא", "צריכא", "שתקפתו", "ועלתה", "תקפתו", "וירדה:"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev liable (negligentAscent heldHer : Bool) := negligentAscent && !heldHer
abbrev accident (diedNaturally fell : Bool) := diedNaturally || !fell

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 0).take 4 = ["מתיב", "רמי", "בר", "חמא"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rami-b-hama» = true ∧
     (words.drop 60).take 6 = ["לא", "צריכא", "שתקפתו", "ועלתה", "תקפתו", "וירדה:"]) ∧
    (liable true false = true ∧ liable true true = false ∧ liable false h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (f : Bool) :
    (inPassage «rami-b-hama» = true ∧
     (words.drop 12).take 7 = ["הא", "מתה", "כדרכה", "הרי", "זה", "אונס", "ופטור"]) ∧
    (accident true f = true ∧ accident false true = false ∧ accident false false = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.TheMountainAirKilledHer
