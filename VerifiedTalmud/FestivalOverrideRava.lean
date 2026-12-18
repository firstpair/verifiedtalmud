import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 133a:9-12. Rava limits the Festival license by excluding preparations and a delayed rite that might otherwise enter by inference.
MODEL: Consider only direct food preparation or the proposed ritual override, with ancillary preparations excluded. Hold all independent permissions aside and assume the rite is due on time exactly when t.
-/
namespace Talmud.FestivalOverrideRava
open Catalog

def test (v : Person) (f p r t : Prop) := v=«rava» ∧ ((f ∧ ¬p) ∨ (r ∧ t))

def attribution10 : List String := ["אמר", "חזקיה", "וכן", "תנא", "דבי", "חזקיה", "אמר", "קרא", "(שמות", "יב,", "י)", "לא", "תותירו", "ממנו", "עד", "בקר", "שאין", "ת\"ל", "עד", "בקר", "מה", "ת\"ל", "עד", "בקר", "בא", "הכתוב", "ליתן", "לו", "בקר", "שני", "לשריפתו"]
def attribution11 : List String := ["אביי", "אמר", "אמר", "קרא", "(במדבר", "כח,", "י)", "עולת", "שבת", "בשבתו", "ולא", "עולת", "חול", "בשבת", "ולא", "עולת", "חול", "בי\"ט"]

def participant (p : Person) : Bool :=
  if p = «hizkiyah-b-hiyya» then decide ((attribution10.drop 0).take 2 = ["אמר", "חזקיה"]) else
  if p = «abaye» then decide ((attribution11.drop 0).take 2 = ["אביי", "אמר"]) else
  false

theorem criterion (f p r : Prop) :
    (participant «hizkiyah-b-hiyya» = true ∧
     participant «abaye» = true) ∧
    (test «rava» f p r True ∧ ¬test «rava» f p r False ↔ r ∧ (¬f ∨ p)) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (f r t : Prop) :
    (participant «hizkiyah-b-hiyya» = true ∧
     participant «abaye» = true) ∧
    (test «rava» f False r t ∧ ¬test «rava» f True r t ↔ f ∧ (¬r ∨ ¬t)) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.FestivalOverrideRava
