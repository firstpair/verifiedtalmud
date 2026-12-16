import VerifiedTalmud.Catalog
/-! 11a:5–6. Hold the breakage fixed and track deliberate scheduling of the work for the festival. Compare a broken item and a batch of preserves. The latter test asks whether some can be eaten during the festival. -/
namespace Talmud.FestivalRepairsAndPreservingFood
open Catalog

def paragraph5 : List String := ["הציר", "והצינור", "והקורה", "והמנעול", "והמפתח", "שנשברו", "מתקנן", "במועד", "ובלבד", "שלא", "יתכוין", "לעשות", "מלאכתו", "במועד"]
def paragraph6 : List String := ["וכל", "כבשין", "שהוא", "יכול", "לאכול", "מהן", "במועד", "כובשן:"]

def words : List String := paragraph5 ++ paragraph6
abbrev repair105 (broken planned : Bool) := broken && !planned
abbrev preserve105 (ready : Bool) := ready

theorem textualCase (p : Bool) :
    ((words.drop 5).take 9 = ["שנשברו", "מתקנן", "במועד", "ובלבד", "שלא", "יתכוין", "לעשות", "מלאכתו", "במועד"]) ∧
    (repair105 true p = false ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p r : Bool) :
    ((words.drop 9).take 5 = ["שלא", "יתכוין", "לעשות", "מלאכתו", "במועד"] ∧
     (words.drop 16).take 6 = ["שהוא", "יכול", "לאכול", "מהן", "במועד", "כובשן:"]) ∧
    (repair105 true p ≠ preserve105 r ↔ p = r) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases r <;> decide

end Talmud.FestivalRepairsAndPreservingFood
