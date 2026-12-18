import VerifiedTalmud.Catalog
/-! 92a:4. Reverse the views; the flag says whether the hand is above three handbreadths. Above three there, below three here. -/
namespace Talmud.AboveOrBelowThree
open Catalog

def words : List String := ["איפוך", "ביד", "חייב", "והתנן", "פשט", "בעל", "הבית", "את", "ידו", "לחוץ", "ונטל", "העני", "מתוכה", "או", "שנתן", "לתוכה", "והכניס", "שניהן", "פטורין", "התם", "למעלה", "מג'", "הכא", "למטה", "מג':"]

abbrev exempt2691 (aboveThree : Bool) : Bool := aboveThree

theorem textualCase  :
    ((words.drop 0).take 3 = ["איפוך", "ביד", "חייב"]) ∧
    (exempt2691 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 19).take 6 = ["התם", "למעלה", "מג'", "הכא", "למטה", "מג':"]) ∧
    (exempt2691 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AboveOrBelowThree
