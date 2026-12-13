import VerifiedTalmud.Catalog
/-! 42b:18–19. Subtracting one unit for the missing component leaves exactly one shared numeral across the two schedules. Scale both schedules by any positive principal. The shared numeral belongs to different cases. -/
namespace Talmud.MissingDoubleMultiples
open Catalog

def paragraph18 : List String := ["יצאו", "קרקעות", "שאין", "מטלטלין", "יצאו", "עבדים", "שהוקשו", "לקרקעות", "יצאו", "שטרות", "שאע\"פ", "שהן", "מטלטלין", "אין", "גופן", "ממון", "הקדש", "רעהו", "כתיב:"]
def paragraph19 : List String := ["(ולא", "תשלומי", "כפל)", "ולא", "ארבעה", "וחמשה:", "מ\"ט", "תשלומי", "ארבעה", "וחמשה", "אמר", "רחמנא", "ולא", "תשלומי", "שלשה", "וארבעה:"]

def words : List String := paragraph18 ++ paragraph19
def reduced (n : Nat) := n - 1

theorem textualCase (n : Nat) :
    ((words.drop 22).take 3 = ["ולא", "ארבעה", "וחמשה:"] ∧
     (words.drop 31).take 4 = ["ולא", "תשלומי", "שלשה", "וארבעה:"]) ∧
    (((n = 4 ∨ n = 5) ∧ (n = reduced 4 ∨ n = reduced 5)) ↔ n = 4) := by
  refine ⟨by decide, ?_⟩
  unfold reduced
  omega

theorem consequence (p : Nat) :
    ((words.drop 26).take 3 = ["תשלומי", "ארבעה", "וחמשה"] ∧
     (words.drop 31).take 4 = ["ולא", "תשלומי", "שלשה", "וארבעה:"]) ∧
    (0 < p → (reduced 4 * p < 4 * p ∧ reduced 5 * p < 5 * p)) := by
  refine ⟨by decide, ?_⟩
  unfold reduced
  omega

end Talmud.MissingDoubleMultiples
