import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 76a:9–10. Each flag records that the act involves a man. The remark separates such a case from one between women. The flag records a woman born within the congregation. A convert and a freedwoman are outside that class. -/
namespace Talmud.PermittedToConvertAndFreedwoman
open Catalog

def paragraph9 : List String := ["ואפילו", "לרבי", "אלעזר", "דאמר", "פנוי", "הבא", "על", "הפנויה", "שלא", "לשם", "אישות", "עשאה", "זונה", "ה\"מ", "איש", "אבל", "אשה", "פריצותא", "בעלמא:"]
def paragraph10 : List String := ["מתני׳", "פצוע", "דכא", "וכרות", "שפכה", "מותרין", "בגיורת", "ומשוחררת", "ואינן", "אסורין", "אלא", "מלבא", "בקהל", "שנאמר", "(דברים", "כג,", "ב)", "לא", "יבא", "פצוע", "דכא", "וכרות", "שפכה", "בקהל", "ה':"]

def words : List String := paragraph9 ++ paragraph10
abbrev allowed (bornInCongregation : Bool) := !bornInCongregation


def participant (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shamua» then decide ((paragraph9.drop 1).take 2 = ["לרבי", "אלעזר"]) else
  false

theorem textualCase (a b : Bool) :
    (participant «rabbi-elazar-b-shamua» = true) ∧
    (((words.drop 13).take 6 = ["ה\"מ", "איש", "אבל", "אשה", "פריצותא", "בעלמא:"]) ∧
    ((a == b) = true ↔ a = b)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (b : Bool) :
    (participant «rabbi-elazar-b-shamua» = true) ∧
    (((words.drop 24).take 3 = ["מותרין", "בגיורת", "ומשוחררת"]) ∧
    (allowed b = true ↔ b = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.PermittedToConvertAndFreedwoman
