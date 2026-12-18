import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 37b:18–19. Three days of labor are fixed; the flag records a respite of a full day before the birth. The first reading is applied with three days and a full day of respite; two days of labor do not reach the measure in this model. -/
namespace Talmud.LaborThenRespite
open Catalog

def paragraph18 : List String := ["אלא", "לאו", "הכי", "קאמר", "קשתה", "שלשה", "ושפתה", "מזה", "ומזה", "או", "שקשתה", "שנים", "ושפתה", "מעת", "לעת", "הרי", "זו", "יולדת", "בזוב", "ותיובתא", "דר'", "חנינא"]
def paragraph19 : List String := ["אמר", "לך", "רבי", "חנינא", "לא", "לעולם", "כדקתני", "והא", "קא", "משמע", "לן", "דאע\"ג", "דמתחיל", "קישוי", "בשלישי", "ושפתה", "מעת", "לעת", "טמאה", "לאפוקי", "מרבי", "חנינא"]

def words : List String := paragraph18 ++ paragraph19
abbrev birthInZiva (laborDays : Nat) (fullDayRespite : Bool) := decide (3 ≤ laborDays) && fullDayRespite


def participant (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((paragraph18.drop 20).take 2 = ["דר'", "חנינא"]) else
  false

theorem textualCase (r : Bool) :
    (participant «rabbi-chanina-b-chama» = true) ∧
    (((words.drop 4).take 5 = ["קשתה", "שלשה", "ושפתה", "מזה", "ומזה"]) ∧
    (birthInZiva 3 r = true ↔ r = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (participant «rabbi-chanina-b-chama» = true) ∧
    (((words.drop 34).take 7 = ["דמתחיל", "קישוי", "בשלישי", "ושפתה", "מעת", "לעת", "טמאה"]) ∧
    (birthInZiva 3 true = true ∧ birthInZiva 2 r = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.LaborThenRespite
