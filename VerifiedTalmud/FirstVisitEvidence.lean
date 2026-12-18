import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Sukkah 47a:1-2. Rav Yosef supports Rabbi Yohanan’s no-blessing ruling with the visiting sages and rules out reliance on an earlier blessing.
MODEL: Assume the only alternative excuse for omission was the once-per-festival view together with a prior blessing. Represent consistency with the observed omission, using the fields tradition as absence of a prior blessing.
-/
namespace Talmud.FirstVisitEvidence
open Catalog

def test (v w : Person) (n p o : Prop) := v=«rav-yosef-b-chiyya» ∧ w=«rabbi-yochanan-b-napacha» ∧ (n ∨ p ∧ o)

def attribution1 : List String := ["לברוכי", "למ\"ד", "שביעי", "לסוכה", "ברוכי", "נמי", "מברכינן", "למ\"ד", "שמיני", "לזה", "ולזה", "ברוכי", "לא", "מברכינן", "אמר", "רב", "יוסף", "נקוט", "דר'", "יוחנן", "בידך", "דרב", "הונא", "בר", "ביזנא", "וכל", "גדולי", "הדור", "איקלעו", "בסוכה", "בשמיני", "ספק", "שביעי", "מיתב", "הוו", "יתבי", "ברוכי", "לא", "בריכי"]

def participant (p : Person) : Bool :=
  if p = «rav-huna-b-bizna» then decide ((attribution1.drop 21).take 4 = ["דרב", "הונא", "בר", "ביזנא"]) else
  false

theorem criterion (n p : Prop) :
    (participant «rav-huna-b-bizna» = true) ∧
    ((test «rav-yosef-b-chiyya» «rabbi-yochanan-b-napacha» n p True ∧ ¬test «rav-yosef-b-chiyya» «rabbi-yochanan-b-napacha» n p False) ↔ ¬n ∧ p) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav-yosef-b-chiyya»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (n o : Prop) :
    (participant «rav-huna-b-bizna» = true) ∧
    (test «rav-yosef-b-chiyya» «rabbi-yochanan-b-napacha» n False o ↔ (test «rav-yosef-b-chiyya» «rabbi-yochanan-b-napacha» n True o ∧ test «rav-yosef-b-chiyya» «rabbi-yochanan-b-napacha» n True (¬o))) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav-yosef-b-chiyya»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.FirstVisitEvidence
