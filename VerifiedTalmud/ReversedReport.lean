import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 43a:12. Rav Ashi challenges a report from Rav Pappa by appealing to possible alignment under movement. The corrected report agrees with him.
MODEL: Test only the reversal of the reported classifications in the two specified cases, with movement as the distinguishing variable.
-/
namespace Talmud.ReversedReport
open Catalog

def test (v : Person) (mobile corrected : Prop) := (v=«rav-ashi» ∧ mobile) ∨ (v=«rav-pappa» ∧ (mobile ↔ corrected))

def attribution12 : List String := ["אבעיא", "להו", "ניקבו", "שניהם", "זה", "שלא", "כנגד", "זה", "מהו", "אמר", "מר", "זוטרא", "משמיה", "דרב", "פפא", "בוושט", "כשר", "בקורקבן", "פסול", "מתקיף", "לה", "רב", "אשי", "אדרבה", "וושט", "דאכלה", "ביה", "ופעיא", "ביה", "רווח", "גמדא", "ליה", "ופשטה", "ליה", "זמנין", "דמיהנדזין", "בהדי", "הדדי", "קורקבן", "דמינח", "נייח", "כדקאי", "קאי", "א\"ל", "רב", "אחא", "בריה", "דרב", "יוסף", "לרב", "אשי", "הכי", "אמרינן", "משמיה", "דמר", "זוטרא", "דאמר", "משמיה", "דרב", "פפא", "כוותיך"]

def participant (p : Person) : Bool :=
  if p = «mar-zutra» then decide ((attribution12.drop 9).take 3 = ["אמר", "מר", "זוטרא"]) else
  if p = «rav-aha-b-yosef» then decide ((attribution12.drop 44).take 5 = ["רב", "אחא", "בריה", "דרב", "יוסף"]) else
  false

theorem identify (m c : Prop) :
    (participant «mar-zutra» = true ∧
     participant «rav-aha-b-yosef» = true) ∧
    ((test «rav-ashi» m True ↔ test «rav-pappa» m c) ↔ c) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav-ashi»,«rav-pappa»] at * <;> grind

theorem flip (c : Prop) :
    (participant «mar-zutra» = true ∧
     participant «rav-aha-b-yosef» = true) ∧
    (test «rav-pappa» True c ↔ ¬test «rav-pappa» False c) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav-ashi»,«rav-pappa»] at * <;> grind

end Talmud.ReversedReport
