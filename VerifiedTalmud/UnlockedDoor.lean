import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.UnlockedDoor
open Catalog
set_option autoImplicit false

def test (p : Person) (f d : Prop) := p=«rav» ∧ f ∨ p=«shmuel-(amora)» ∧ d

def attribution4 : List String := ["אמר", "רב", "יהודה", "הכי", "קאמר", "כיצד", "מערבין", "מבואות", "המפולשין", "לרשות", "הרבים", "עושה", "צורת", "הפתח", "מכאן", "ולחי", "וקורה", "מכאן"]
def attribution5 : List String := ["איתמר", "רב", "אמר", "הילכתא", "כתנא", "קמא", "ושמואל", "אמר", "הלכה", "כחנניה"]
def attribution6 : List String := ["איבעיא", "להו", "לחנניה", "אליבא", "דבית", "הלל", "צריך", "לנעול", "או", "אין", "צריך", "לנעול", "ת\"ש", "דאמר", "רב", "יהודה", "אמר", "שמואל", "אינו", "צריך", "לנעול", "וכן", "א\"ר", "מתנה", "אמר", "שמואל", "אינו", "צריך", "לנעול", "איכא", "דאמרי", "אמר", "רב", "מתנה", "בדידי", "הוה", "עובדא", "ואמר", "לי", "שמואל", "אין", "צריך", "לנעול"]

def participant (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution4.drop 1).take 2 = ["רב", "יהודה"]) else
  if p = «hananyah» then decide ((attribution5.drop 9).take 1 = ["כחנניה"]) else
  if p = «rav-matenah» then decide ((attribution6.drop 31).take 3 = ["אמר", "רב", "מתנה"]) else
  false

theorem distinction (f d : Prop) (x : d → f) : (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «hananyah» = true ∧
     participant «rav-matenah» = true) ∧
    (¬(test «rav» f d ↔ test «shmuel-(amora)» f d) ↔ f ∧ ¬d) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rav» ≠ «shmuel-(amora)» := by decide
  unfold test at *
  grind

theorem locking (f d l : Prop) (h : d → f) : (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «hananyah» = true ∧
     participant «rav-matenah» = true) ∧
    ((test «rav» f d ∧ test «shmuel-(amora)» f d ∧ ¬l) ↔ d ∧ ¬l) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rav» ≠ «shmuel-(amora)» := by decide
  unfold test at *
  grind

end Talmud.UnlockedDoor
