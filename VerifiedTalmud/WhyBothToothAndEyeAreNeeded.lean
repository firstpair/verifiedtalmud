import VerifiedTalmud.Catalog
/-! 24b:1. The eye supplies the nonreplacement feature for this argument. Limit the comparison to the three examples in the explanation. Use congenital in the sense of the textual contrast between eye and tooth. -/
namespace Talmud.WhyBothToothAndEyeAreNeeded
open Catalog

def words : List String := ["שן", "דחלב", "כתב", "רחמנא", "עין", "ואי", "כתב", "רחמנא", "עין", "ה\"א", "מה", "עין", "שנברא", "עמו", "אף", "כל", "שנברא", "עמו", "אבל", "שן", "לא", "צריכא"]

inductive Part where | eye | adultTooth | milkTooth deriving DecidableEq
abbrev permanent (p : Part) := p ≠ .milkTooth
abbrev congenital (p : Part) := p = .eye

theorem textualCase  :
    ((words.drop 0).take 5 = ["שן", "דחלב", "כתב", "רחמנא", "עין"]) ∧
    (¬ permanent .milkTooth ∧ permanent .adultTooth) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Part) :
    ((words.drop 10).take 12 = ["מה", "עין", "שנברא", "עמו", "אף", "כל", "שנברא", "עמו", "אבל", "שן", "לא", "צריכא"]) ∧
    ((permanent p ∧ ¬ congenital p) ↔ p = .adultTooth) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.WhyBothToothAndEyeAreNeeded
