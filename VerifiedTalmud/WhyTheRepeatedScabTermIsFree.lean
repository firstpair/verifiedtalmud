import VerifiedTalmud.Catalog
/-! 43a:9. Assume the passage’s ordering by repulsiveness. The inference transfers disqualification from scurvy to scab. Compare derivability before and after removing the explicit clause. This explains its availability for the verbal analogy. -/
namespace Talmud.WhyTheRepeatedScabTermIsFree
open Catalog

def words : List String := ["לאיי", "אפנויי", "מפני", "לכתוב", "רחמנא", "ילפת", "ולא", "בעי", "גרב", "ואנא", "אמינא", "ומה", "ילפת", "דלא", "מאיסא", "הוי", "מומא", "גרב", "דמאיס", "לא", "כל", "שכן", "גרב", "גרב", "דכתב", "רחמנא", "למה", "לי", "לאפנויי"]

abbrev derivable (explicitScab scurvy inference : Bool) := explicitScab || (scurvy && inference)

theorem textualCase (s : Bool) :
    ((words.drop 11).take 11 = ["ומה", "ילפת", "דלא", "מאיסא", "הוי", "מומא", "גרב", "דמאיס", "לא", "כל", "שכן"]) ∧
    (derivable false s true = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s i : Bool) :
    ((words.drop 22).take 7 = ["גרב", "גרב", "דכתב", "רחמנא", "למה", "לי", "לאפנויי"]) ∧
    (derivable true s i = derivable false s i ↔ s = true ∧ i = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases i <;> decide

end Talmud.WhyTheRepeatedScabTermIsFree
