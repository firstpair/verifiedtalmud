import VerifiedTalmud.Catalog
/-! 33b:16–17. Count completed crop years after sale and compare the ordinary two-year minimum with the Levite’s immediate right. Fix the conditions for an ordinary consecrated field to pass to the priests at Jubilee. The Levite retains redemption. -/
namespace Talmud.TwoLimitsOnPerpetualRedemption
open Catalog

def paragraph16 : List String := ["הכהנים", "והלוים", "מוכרין", "לעולם", "וגואלין", "לעולם:", "תנו", "רבנן", "גאולת", "עולם", "תהיה", "ללוים", "מה", "תלמוד", "לאמר", "לפי", "שנאמר", "(ויקרא", "כה,", "טו)", "במספר", "שני", "תבואות", "ימכר", "לך", "יכול", "אף", "זה", "כן", "תלמוד", "לומר", "(ויקרא", "כה,", "לב)", "גאולת", "עולם", "תהיה", "ללוים"]
def paragraph17 : List String := ["לפי", "שנאמר", "(ויקרא", "כז,", "כא)", "והיה", "השדה", "בצאתו", "ביובל", "קודש", "לה'", "יכול", "אף", "זה", "כן", "תלמוד", "לאמר", "גאולת", "עולם", "תהיה", "ללוים"]

def words : List String := paragraph16 ++ paragraph17
abbrev saleEligible (levite : Bool) (years : Nat) := levite = true ∨ 2 ≤ years
abbrev passesToPriests (levite jubilee : Bool) := jubilee && !levite

theorem textualCase (y : Nat) :
    ((words.drop 20).take 5 = ["במספר", "שני", "תבואות", "ימכר", "לך"] ∧
     (words.drop 34).take 4 = ["גאולת", "עולם", "תהיה", "ללוים"]) ∧
    ((saleEligible true y ∧ ¬ saleEligible false y) ↔ y < 2) := by
  refine ⟨by decide, ?_⟩
  simp [saleEligible]

theorem consequence (j : Bool) :
    ((words.drop 43).take 6 = ["והיה", "השדה", "בצאתו", "ביובל", "קודש", "לה'"] ∧
     (words.drop 55).take 4 = ["גאולת", "עולם", "תהיה", "ללוים"]) ∧
    (passesToPriests false j ≠ passesToPriests true j ↔ j = true) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

end Talmud.TwoLimitsOnPerpetualRedemption
