import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.NeedDeclaration
open Catalog
set_option autoImplicit false

def rule (p : Person) (o r : Prop) := p=«mar-zutra» ∧ (o ∨ r)

def attribution2 : List String := ["רב", "אשי", "מתני", "הכי", "מר", "זוטרא", "מתני", "הכי", "אמר", "רב", "יהודה", "אמר", "שמואל", "חיה", "כל", "זמן", "שהקבר", "פתוח", "בין", "אמרה", "צריכה", "אני", "ובין", "אמרה", "אין", "צריכה", "אני", "מחללין", "עליה", "את", "השבת", "נסתם", "הקבר", "אמרה", "צריכה", "אני", "מחללין", "עליה", "את", "השבת", "לא", "אמרה", "צריכה", "אני", "אין", "מחללין", "עליה", "את", "השבת"]
def attribution3 : List String := ["א\"ל", "רבינא", "למרימר", "מר", "זוטרא", "מתני", "לקולא", "ורב", "אשי", "מתני", "לחומרא", "הלכתא", "כמאן", "א\"ל", "הלכה", "כמר", "זוטרא", "ספק", "נפשות", "להקל"]

def participant (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((attribution2.drop 0).take 2 = ["רב", "אשי"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution2.drop 9).take 2 = ["רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((attribution2.drop 12).take 1 = ["שמואל"]) else
  if p = «ravina-(i)» then decide ((attribution3.drop 1).take 1 = ["רבינא"]) else
  if p = «mareimar» then decide ((attribution3.drop 2).take 1 = ["למרימר"]) else
  false

theorem request (o : Prop) : (participant «rav-ashi» = true ∧
     participant «rav-yehudah-b-yechezkel» = true ∧
     participant «shmuel-(amora)» = true ∧
     participant «ravina-(i)» = true ∧
     participant «mareimar» = true) ∧
    ((rule «mar-zutra» o True ∧ ¬rule «mar-zutra» o False) ↔ ¬o) := by
  refine ⟨by decide, ?_⟩
  unfold rule at *
  grind

theorem closure (r : Prop) : (participant «rav-ashi» = true ∧
     participant «rav-yehudah-b-yechezkel» = true ∧
     participant «shmuel-(amora)» = true ∧
     participant «ravina-(i)» = true ∧
     participant «mareimar» = true) ∧
    ((rule «mar-zutra» True r ∧ ¬rule «mar-zutra» False r) ↔ ¬r) := by
  refine ⟨by decide, ?_⟩
  unfold rule at *
  grind

end Talmud.NeedDeclaration
