import VerifiedTalmud.Catalog
/-! 28a:25–26. Compare opposite substitutions only. The more costly offering fulfills the poor person’s obligation. Compare the two specified obligations with the ordinary matching offerings assumed valid. False in the first argument denotes defiling the Temple. -/
namespace Talmud.WhenTheLessCostlyOfferingDischarges
open Catalog

def paragraph25 : List String := ["אי", "הכי", "אפילו", "מצורע", "עני", "נמי", "שהביא", "קרבן", "עשיר", "לא", "יצא", "לאיי", "הא", "אהדריה", "קרא", "תורת", "והתניא", "תורת", "לרבות", "מצורע", "עני", "שהביא", "קרבן", "עשיר", "יצא", "יכול", "אפילו", "עשיר", "שהביא", "קרבן", "עני", "שיצא", "תלמוד", "לומר", "זאת"]
def paragraph26 : List String := ["ולילף", "מיניה", "אמר", "קרא", "(ויקרא", "יד,", "כא)", "ואם", "דל", "הוא", "ואין", "ידו", "משגת", "מצורע", "הוא", "דעשיר", "שהביא", "קרבן", "עני", "הוא", "דלא", "יצא", "אבל", "מטמא", "מקדש", "עשיר", "שהביא", "קרבן", "עני", "יצא:"]

def words : List String := paragraph25 ++ paragraph26
abbrev discharged (leper wealthy costly : Bool) := !(leper && wealthy && !costly)

theorem textualCase (w : Bool) :
    ((words.drop 17).take 8 = ["תורת", "לרבות", "מצורע", "עני", "שהביא", "קרבן", "עשיר", "יצא"] ∧
     (words.drop 25).take 10 = ["יכול", "אפילו", "עשיר", "שהביא", "קרבן", "עני", "שיצא", "תלמוד", "לומר", "זאת"]) ∧
    (discharged true w (!w) = true ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w c : Bool) :
    ((words.drop 57).take 8 = ["אבל", "מטמא", "מקדש", "עשיר", "שהביא", "קרבן", "עני", "יצא:"]) ∧
    (discharged true w c ≠ discharged false w c ↔ w = true ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases c <;> decide

end Talmud.WhenTheLessCostlyOfferingDischarges
