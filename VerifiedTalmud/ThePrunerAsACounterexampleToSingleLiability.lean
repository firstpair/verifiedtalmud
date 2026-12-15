import VerifiedTalmud.Catalog
/-! 2b:6–7. Count the planting aspect of pruning and the harvesting aspect supplied by needing the wood. The source gives no numbered Kahana identity. Compare only these two stated grounds. The objection remains a difficulty for the single-liability proposal. -/
namespace Talmud.ThePrunerAsACounterexampleToSingleLiability
open Catalog

def paragraph6 : List String := ["וכי", "תימא", "כל", "היכא", "דאיכא", "תרתי", "לא", "מיחייב", "אלא", "חדא", "והאמר", "רב", "כהנא", "זומר", "וצריך", "לעצים", "חייב", "שתים", "אחת", "משום", "נוטע", "ואחת", "משום", "קוצר"]
def paragraph7 : List String := ["קשיא"]

def words : List String := paragraph6 ++ paragraph7
abbrev count (wood : Bool) : Nat := 1 + if wood then 1 else 0

theorem textualCase  :
    ((words.drop 13).take 11 = ["זומר", "וצריך", "לעצים", "חייב", "שתים", "אחת", "משום", "נוטע", "ואחת", "משום", "קוצר"]) ∧
    (count true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w : Bool) :
    ((words.drop 2).take 8 = ["כל", "היכא", "דאיכא", "תרתי", "לא", "מיחייב", "אלא", "חדא"] ∧
     (words.drop 24).take 1 = ["קשיא"]) ∧
    (1 < count w ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.ThePrunerAsACounterexampleToSingleLiability
