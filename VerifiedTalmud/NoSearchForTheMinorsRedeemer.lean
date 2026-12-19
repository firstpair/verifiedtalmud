import VerifiedTalmud.Catalog
/-! 69a:1. The flag says whether he is an adult. No search. -/
namespace Talmud.NoSearchForTheMinorsRedeemer
open Catalog

def words : List String := ["ואמר", "רחמנא", "איש", "איש", "אתה", "צריך", "לחזור", "עליו", "אם", "יש", "לו", "גואלין", "ואם", "לאו", "קטן", "אי", "אתה", "צריך", "לחזור", "עליו", "בידוע", "שאין", "לו", "גואלין"]

abbrev search3774 (adult : Bool) : Bool := adult

theorem textualCase  :
    ((words.drop 2).take 10 = ["איש", "איש", "אתה", "צריך", "לחזור", "עליו", "אם", "יש", "לו", "גואלין"]) ∧
    (search3774 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 8 = ["ואם", "לאו", "קטן", "אי", "אתה", "צריך", "לחזור", "עליו"]) ∧
    (search3774 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoSearchForTheMinorsRedeemer
