import VerifiedTalmud.Catalog
/-! 11a:18–19. The alternative hypothesis continues at 11b paragraph 1. A precaution based on the whole case could produce the same prohibition. Model the reasoning of the text only. Hold the independent decree fixed across the competing explanations. Only its absence makes the indicator decisive in this model. -/
namespace Talmud.TheAlternativeDecreeAtThePageBreak
open Catalog

def paragraph18 : List String := ["מאי", "קמ\"ל", "דאין", "מקצת", "שליא", "בלא", "ולד", "תנינא", "שליא", "שיצתה", "מקצתה", "אסורה", "באכילה", "סימן", "ולד", "באשה", "סימן", "ולד", "בבהמה"]
def paragraph19 : List String := ["אי", "ממתני'", "הוה", "אמינא"]

def words : List String := paragraph18 ++ paragraph19
abbrev barred (indicator decree : Bool) := indicator || decree

theorem textualCase (i : Bool) :
    ((words.drop 8).take 5 = ["שליא", "שיצתה", "מקצתה", "אסורה", "באכילה"] ∧
     (words.drop 19).take 4 = ["אי", "ממתני'", "הוה", "אמינא"]) ∧
    (barred i true = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (d : Bool) :
    ((words.drop 2).take 5 = ["דאין", "מקצת", "שליא", "בלא", "ולד"] ∧
     (words.drop 13).take 6 = ["סימן", "ולד", "באשה", "סימן", "ולד", "בבהמה"]) ∧
    (barred true d ≠ barred false d ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.TheAlternativeDecreeAtThePageBreak
