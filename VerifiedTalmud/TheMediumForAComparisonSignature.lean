import VerifiedTalmud.Catalog
/-! 21a:8. The shard is chosen over parchment to avoid later misuse of the sample as a debt instrument. Assume a valid debt. In the comparison a handwritten acknowledgment alone supports collection from unsold assets, while a witnessed note also reaches sold land. -/
namespace Talmud.TheMediumForAComparisonSignature
open Catalog

def words : List String := ["ודוקא", "אחספא", "אבל", "אמגלתא", "לא", "דלמא", "משכח", "לה", "איניש", "דלא", "מעלי", "וכתב", "עילויה", "מאי", "דבעי", "ותנן", "הוציא", "עליו", "כתב", "ידו", "שהוא", "חייב", "לו", "גובה", "מנכסים", "בני", "חורין"]

abbrev sample641 (parchment : Bool) := !parchment
abbrev collectible641 (sold witnessed : Bool) := !sold || witnessed

theorem textualCase  :
    ((words.drop 0).take 5 = ["ודוקא", "אחספא", "אבל", "אמגלתא", "לא"]) ∧
    (sample641 false = true ∧ sample641 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    ((words.drop 16).take 11 = ["הוציא", "עליו", "כתב", "ידו", "שהוא", "חייב", "לו", "גובה", "מנכסים", "בני", "חורין"]) ∧
    (collectible641 s false ≠ collectible641 s true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TheMediumForAComparisonSignature
