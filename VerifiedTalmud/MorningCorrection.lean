import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.MorningCorrection
open Catalog
set_option autoImplicit false

def lesson (p : Person) (m e : Prop) := (p=«rav» ∧ m ∨ p=«levi-b-sisi» ∧ ¬m) ∧ (e ↔ ¬m)

def attribution6 : List String := ["אמר", "רב", "לעולם", "אל", "ימנע", "אדם", "עצמו", "מבית", "המדרש", "אפילו", "שעה", "אחת", "דאנא", "ולוי", "הוינן", "קמיה", "דרבי", "כי", "אמרה", "להא", "שמעתא", "באורתא", "אמר", "מותרין", "באכילה", "בצפרא", "אמר", "מותרין", "לקבל", "אנא", "דהואי", "בי", "מדרשא", "הדרי", "בי", "לוי", "דלא", "הוה", "בי", "מדרשא", "לא", "הדר", "ביה"]

def participant (p : Person) : Bool :=
  if p = «rabi» then decide ((attribution6.drop 15).take 2 = ["קמיה", "דרבי"]) else
  false

theorem conflict (m n e b : Prop) (x : lesson «rav» m e) (y : lesson «levi-b-sisi» n b) : (participant «rabi» = true) ∧
    ((m ↔ ¬n) ∧ (e ↔ ¬b)) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rav» ≠ «levi-b-sisi» := by decide
  unfold lesson at *
  grind

theorem unique_report (m e : Prop) : (participant «rabi» = true) ∧
    ((lesson «rav» m e ∨ lesson «levi-b-sisi» m e) ↔ (m ↔ ¬e)) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rav» ≠ «levi-b-sisi» := by decide
  unfold lesson at *
  grind

end Talmud.MorningCorrection
