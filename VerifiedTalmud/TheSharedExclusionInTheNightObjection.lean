import VerifiedTalmud.Catalog
/-! 36b:3. The question addressed to the account of Rabba bar Rav Huna assumes a common source for exclusion. It tests a proposed resolution. Excluding night when Shabbat is excluded is the contrapositive of the first implication. -/
namespace Talmud.TheSharedExclusionInTheNightObjection
open Catalog

def words : List String := ["מאי", "קסבר", "אי", "קסבר", "לילה", "זמן", "תפילין", "שבת", "נמי", "זמן", "תפילין", "אי", "קסבר", "שבת", "לאו", "זמן", "תפילין", "לילה", "נמי", "לאו", "זמן", "תפילין", "דמהיכא", "דממעטא", "שבת", "מהתם", "ממעטי", "לילות"]

abbrev challenge714 (night sabbath : Bool) := night = true → sabbath = true

theorem textualCase (n s : Bool) :
    ((words.drop 2).take 9 = ["אי", "קסבר", "לילה", "זמן", "תפילין", "שבת", "נמי", "זמן", "תפילין"]) ∧
    (¬ challenge714 n s ↔ n = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases s <;> decide

theorem consequence (n s : Bool) :
    ((words.drop 11).take 11 = ["אי", "קסבר", "שבת", "לאו", "זמן", "תפילין", "לילה", "נמי", "לאו", "זמן", "תפילין"]) ∧
    (challenge714 n s ↔ (s = false → n = false)) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases s <;> decide

end Talmud.TheSharedExclusionInTheNightObjection
