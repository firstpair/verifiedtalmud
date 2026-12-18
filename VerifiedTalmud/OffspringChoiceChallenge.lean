import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 78a:15-17. Abaye tests Rabbi Yohanan’s reported choice of offerings against competing accounts of separate status.
MODEL: Test one selected offering. The joint designation analogy permits choosing the offspring only under independent status, with exactly one selected.
-/
namespace Talmud.OffspringChoiceChallenge
open Catalog

def test (v w : Person) (i m o : Prop) := v=«abaye» ∧ w=«rabbi-yochanan-b-napacha» ∧ ((m ↔ ¬o) ∧ (o → i))

def attribution16 : List String := ["אי", "אמרת", "בשלמא", "עובר", "לאו", "ירך", "אמו", "הוא", "הוה", "ליה", "כמפריש", "שתי", "חטאות", "לאחריות", "ואמר", "רב", "אושעיא", "הפריש", "שתי", "חטאות", "לאחריות", "מתכפר", "באחת", "מהן", "והשניה", "תרעה"]

def participant (p : Person) : Bool :=
  if p = «rav-hoshaya» then decide ((attribution16.drop 15).take 2 = ["רב", "אושעיא"]) else
  false

theorem criterion (m o : Prop) :
    (participant «rav-hoshaya» = true) ∧
    (test «abaye» «rabbi-yochanan-b-napacha» True m o ∧ ¬test «abaye» «rabbi-yochanan-b-napacha» False m o ↔ ¬m ∧ o) := by
  refine ⟨by decide, ?_⟩
  simp [test,«abaye»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (i m : Prop) :
    (participant «rav-hoshaya» = true) ∧
    (test «abaye» «rabbi-yochanan-b-napacha» i m False ∧ test «abaye» «rabbi-yochanan-b-napacha» i (¬m) True ↔ i ∧ m) := by
  refine ⟨by decide, ?_⟩
  simp [test,«abaye»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.OffspringChoiceChallenge
