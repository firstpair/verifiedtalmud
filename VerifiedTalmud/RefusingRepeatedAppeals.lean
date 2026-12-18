import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Sotah 13b:13-15. One interpretation of the reply to Moses averts judgments of a harsh master and a stubborn student.
MODEL: Test the stated concern where further appeals could prompt either judgment. Do not identify the other interpretations with this rationale.
-/
namespace Talmud.RefusingRepeatedAppeals
open Catalog

def test (v : Person) (p h s : Prop) := v=«moses» ∧ (p ∧ (h ∨ s))

def attribution13 : List String := ["מי", "לנו", "גדול", "ממשה", "וכו'", "(דברים", "ג,", "כו)", "ויאמר", "ה'", "אלי", "רב", "לך", "א\"ר", "לוי", "ברב", "בישר", "ברב", "בישרוהו", "ברב", "בישר", "(במדבר", "טז,", "ג)", "רב", "לכם", "ברב", "בישרוהו", "רב", "לך"]
def attribution14 : List String := ["דבר", "אחר", "רב", "לך", "רב", "יש", "לך", "ומנו", "יהושע"]
def attribution15 : List String := ["דבר", "אחר", "רב", "לך", "שלא", "יאמרו", "הרב", "כמה", "קשה", "ותלמיד", "כמה", "סרבן", "וכל", "כך", "למה", "תנא", "דבי", "ר'", "ישמעאל", "לפום", "גמלא", "שיחנא"]

def participant (p : Person) : Bool :=
  if p = «rabbi-levi» then decide ((attribution13.drop 14).take 1 = ["לוי"]) else
  if p = «joshua» then decide ((attribution14.drop 8).take 1 = ["יהושע"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((attribution15.drop 18).take 1 = ["ישמעאל"]) else
  false

theorem criterion (p h s : Prop) :
    (participant «rabbi-levi» = true ∧
     participant «joshua» = true ∧
     participant «rabbi-yishmael-b-elisha» = true) ∧
    (test «moses» p h s ∧ ¬test «moses» p False s ↔ p ∧ h ∧ ¬s) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (p h s : Prop) :
    (participant «rabbi-levi» = true ∧
     participant «joshua» = true ∧
     participant «rabbi-yishmael-b-elisha» = true) ∧
    (test «moses» p False s ∧ test «moses» p h False ↔ p ∧ h ∧ s) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.RefusingRepeatedAppeals
