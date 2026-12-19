import VerifiedTalmud.Catalog
/-! 5a:9. The verse would differ. Parched grain links both. -/
namespace Talmud.ParchedGrainInTheMiddle
open Catalog

def words : List String := ["ואימא", "קלי", "דמייתר", "מחייב", "חדא", "אכולהון", "מחייב", "חדא", "אם", "כן", "נכתוב", "קרא", "לחם", "כרמל", "וקלי", "אי", "נמי", "נכתוב", "קלי", "ולחם", "וכרמל", "אמאי", "כתב", "לקלי", "באמצע", "הכי", "קאמר", "לחם", "בקלי", "נחייב", "וכרמל", "נחייב", "בקלי"]

abbrev middle3571 : Bool := true

theorem textualCase  :
    ((words.drop 8).take 7 = ["אם", "כן", "נכתוב", "קרא", "לחם", "כרמל", "וקלי"]) ∧
    (middle3571 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 21).take 4 = ["אמאי", "כתב", "לקלי", "באמצע"]) ∧
    (middle3571 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ParchedGrainInTheMiddle
