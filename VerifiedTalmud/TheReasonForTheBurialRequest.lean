import VerifiedTalmud.Catalog
import VerifiedTalmud.TheRequestedSignAtPamyas
/-! 98b:1. Rabbi Yosei ben Kisma’s speech runs from 98a:18–21 into this paragraph. The final possessive noun of the request and the repeated noun in the prediction refer to a coffin. Represent the anticipated use of a coffin by a predicate. One counterexample suffices. This tests the scope of the prediction without asserting its fulfillment. -/
namespace Talmud.TheReasonForTheBurialRequest
open Catalog

def words : List String := ["שאין", "כל", "דקל", "ודקל", "שבבבל", "שאין", "סוס", "של", "פרסיים", "נקשר", "בו", "ואין", "לך", "כל", "ארון", "וארון", "שבארץ", "ישראל", "שאין", "סוס", "מדי", "אוכל", "בו", "תבן"]

abbrev request1717 := Talmud.TheRequestedSignAtPamyas.paragraph21
def inPassage (p : Person) : Bool := [«rabbi-yose-b-kisma»].contains p

theorem textualCase  :
    (inPassage «rabbi-yose-b-kisma» = true ∧
     (words.drop 11).take 7 = ["ואין", "לך", "כל", "ארון", "וארון", "שבארץ", "ישראל"]) ∧
    (request1717.getLast? = some "ארוני" ∧ (words.drop 14).take 2 = ["ארון","וארון"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (used : Nat → Prop) :
    (inPassage «rabbi-yose-b-kisma» = true ∧
     (words.drop 18).take 6 = ["שאין", "סוס", "מדי", "אוכל", "בו", "תבן"]) ∧
    ((∃ x, ¬ used x) → ¬ (∀ x, used x)) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨x,h⟩ allUsed; exact h (allUsed x)

end Talmud.TheReasonForTheBurialRequest
