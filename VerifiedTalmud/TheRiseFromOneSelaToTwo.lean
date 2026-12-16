import VerifiedTalmud.Catalog
/-! 27a:14. The baraita denies fulfillment despite the later two sela value. A test using only the final valuation would accept this case. Compare the two arithmetic tests in whole sela units. This computes the change of valuation without extending the ruling to other cases. -/
namespace Talmud.TheRiseFromOneSelaToTwo
open Catalog

def words : List String := ["מאי", "הוי", "עלה", "תא", "שמע", "בשעת", "הפרשה", "יפה", "סלע", "בשעת", "כפרה", "יפה", "שתי", "סלעים", "לא", "יצא"]

abbrev reaches107 (value : Nat) := 2 ≤ value

theorem textualCase  :
    ((words.drop 5).take 11 = ["בשעת", "הפרשה", "יפה", "סלע", "בשעת", "כפרה", "יפה", "שתי", "סלעים", "לא", "יצא"]) ∧
    (¬ reaches107 1 ∧ reaches107 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (v g : Nat) :
    ((words.drop 5).take 4 = ["בשעת", "הפרשה", "יפה", "סלע"] ∧
     (words.drop 9).take 5 = ["בשעת", "כפרה", "יפה", "שתי", "סלעים"]) ∧
    ((¬ reaches107 v ∧ reaches107 (v + g)) ↔ v < 2 ∧ 2 - v ≤ g) := by
  refine ⟨by decide, ?_⟩
  unfold reaches107
  omega

end Talmud.TheRiseFromOneSelaToTwo
