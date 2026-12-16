import VerifiedTalmud.Catalog
/-! 9a:12–13. Count the opening day as day one. Each skipped date increases the final calendar date by one. The renewed objection allows gaps. The reply invokes the otherwise redundant verses. A single skipped day already moves the endpoint beyond the continuous count. -/
namespace Talmud.TwelveUninterruptedDays
open Catalog

def paragraph12 : List String := ["ודלמא", "ימים", "הראויין", "כתיב", "קרא", "אחרינא", "(במדבר", "ז,", "עח)", "ביום", "שנים", "עשר", "יום", "מה", "יום", "כולו", "רצוף", "אף", "שנים", "עשר", "יום", "כולן", "רצופין"]
def paragraph13 : List String := ["ודלמא", "הכא", "נמי", "ימים", "הראויין", "אם", "כן", "תרי", "קראי", "למה", "לי"]

def words : List String := paragraph12 ++ paragraph13
abbrev twelfth180 (start gaps : Nat) := start + 11 + gaps

theorem textualCase (s g : Nat) :
    ((words.drop 9).take 4 = ["ביום", "שנים", "עשר", "יום"] ∧
     (words.drop 13).take 10 = ["מה", "יום", "כולו", "רצוף", "אף", "שנים", "עשר", "יום", "כולן", "רצופין"]) ∧
    (twelfth180 s g = s+11 ↔ g = 0) := by
  refine ⟨by decide, ?_⟩
  unfold twelfth180
  omega

theorem consequence (s g : Nat) :
    ((words.drop 23).take 5 = ["ודלמא", "הכא", "נמי", "ימים", "הראויין"] ∧
     (words.drop 28).take 6 = ["אם", "כן", "תרי", "קראי", "למה", "לי"]) ∧
    (twelfth180 s 0 < twelfth180 s g ↔ 1 ≤ g) := by
  refine ⟨by decide, ?_⟩
  unfold twelfth180
  omega

end Talmud.TwelveUninterruptedDays
