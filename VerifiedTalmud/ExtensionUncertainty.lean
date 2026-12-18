import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 45a:11-12. Rava distinguishes natural extension from one imposed by force, leaving voluntary strain under debate.
MODEL: Test two possible treatments of the disputed self-induced extension without settling that question. Assume an otherwise qualifying case with no additional grounds of invalidity.
-/
namespace Talmud.ExtensionUncertainty
open Catalog

def test (v : Person) (e s b : Prop) := v=«rava» ∧ (¬e ∧ (¬s ∨ b))

def attribution11 : List String := ["תנא", "רבי", "חייא", "בר", "יוסף", "קמיה", "דרבי", "יוחנן", "כל", "הצואר", "כולו", "כשר", "לשחיטה", "מטבעת", "הגדולה", "עד", "כנפי", "ריאה", "התחתונה", "אמר", "רבא", "תחתונה", "שהיא", "עליונה", "שאני", "אומר", "כל", "שפושטת", "צוארה", "ורועה", "ובלבד", "שלא", "תאנס"]
def attribution12 : List String := ["בעי", "רב", "חנינא", "ואיתימא", "רב", "חנניה", "אנסה", "עצמה", "מהו", "תיקו", "יתיב", "רבי", "יוחנן", "ורשב\"ל", "נפק", "מילתא", "מבינייהו", "אנס", "בסימנים", "ושחט", "פסולה", "ניקב", "הקנה", "למטה", "מן", "החזה", "נידון", "כריאה"]

def participant (p : Person) : Bool :=
  if p = «rav-hiyya-b-yosef» then decide ((attribution11.drop 1).take 4 = ["רבי", "חייא", "בר", "יוסף"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution11.drop 6).take 2 = ["דרבי", "יוחנן"]) else
  if p = «rav-hanina-chullin-45a» then decide ((attribution12.drop 1).take 2 = ["רב", "חנינא"]) else
  if p = «rav-hananya» then decide ((attribution12.drop 4).take 2 = ["רב", "חנניה"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((attribution12.drop 13).take 1 = ["ורשב\"ל"]) else
  false

theorem criterion (e s : Prop) :
    (participant «rav-hiyya-b-yosef» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rav-hanina-chullin-45a» = true ∧
     participant «rav-hananya» = true ∧
     participant «rabbi-shimon-b-lakish» = true) ∧
    (test «rava» e s True ∧ ¬test «rava» e s False ↔ ¬e ∧ s) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (e s b : Prop) (h : ¬test «rava» e s b) :
    (participant «rav-hiyya-b-yosef» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rav-hanina-chullin-45a» = true ∧
     participant «rav-hananya» = true ∧
     participant «rabbi-shimon-b-lakish» = true) ∧
    (test «rava» False s b ↔ e ∧ (¬s ∨ b)) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.ExtensionUncertainty
