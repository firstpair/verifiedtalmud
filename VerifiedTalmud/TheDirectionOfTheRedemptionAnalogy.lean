import VerifiedTalmud.Catalog
/-! 30a:15–16. Model the two possible redemption sums in common units. Choosing the smaller benefits the redeemer strictly when the two differ. The repeated redemption term transfers the favorable direction from the Hebrew servant to the field. The chosen payment exceeds neither candidate. -/
namespace Talmud.TheDirectionOfTheRedemptionAnalogy
open Catalog

def paragraph15 : List String := ["וממאי", "דלקולא", "דלמא", "לחומרא"]
def paragraph16 : List String := ["לא", "ס\"ד", "דגמר", "{ויקרא", "כה", "}", "גאולה", "{ויקרא", "כה", "}", "גאולה", "מעבד", "עברי"]

def words : List String := paragraph15 ++ paragraph16
abbrev lenient124 (a b : Nat) := min a b

theorem textualCase (a b : Nat) :
    ((words.drop 0).take 4 = ["וממאי", "דלקולא", "דלמא", "לחומרא"]) ∧
    (min a b < max a b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Nat) :
    ((words.drop 10).take 7 = ["גאולה", "{ויקרא", "כה", "}", "גאולה", "מעבד", "עברי"]) ∧
    (lenient124 a b ≤ a ∧ lenient124 a b ≤ b) := by
  refine ⟨by decide, ?_⟩
  unfold lenient124
  omega

end Talmud.TheDirectionOfTheRedemptionAnalogy
