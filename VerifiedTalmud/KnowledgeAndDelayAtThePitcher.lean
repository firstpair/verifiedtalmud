import VerifiedTalmud.Catalog
/-! 106a:1. The household pours off water from the mouth of the pitcher. One represents the reported delay before this practice was known. The counterfactual removes the delay entirely. The unit records occurrence rather than elapsed time. -/
namespace Talmud.KnowledgeAndDelayAtThePitcher
open Catalog

def words : List String := ["חזנהו", "דקא", "שדו", "מיא", "מפומא", "דחצבא", "אמר", "אי", "הוה", "ידענא", "דרגיליתו", "למיעבד", "הכי", "לא", "איעכבי"]

abbrev delay405 (known : Bool) := if known then 0 else 1

theorem textualCase  :
    ((words.drop 0).take 6 = ["חזנהו", "דקא", "שדו", "מיא", "מפומא", "דחצבא"]) ∧
    (delay405 false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 8 = ["אי", "הוה", "ידענא", "דרגיליתו", "למיעבד", "הכי", "לא", "איעכבי"]) ∧
    (delay405 true = 0 ∧ delay405 true < delay405 false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.KnowledgeAndDelayAtThePitcher
