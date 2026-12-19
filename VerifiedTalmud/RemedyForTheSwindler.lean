import VerifiedTalmud.Catalog
/-! 4b:5. For the swindler. Also. -/
namespace Talmud.RemedyForTheSwindler
open Catalog

def words : List String := ["ותנא", "תקנתא", "לרמאי", "קמ\"ל", "אמר", "ליה", "ורישא", "לאו", "תקנתא", "לרמאי", "הוא"]

abbrev remedy4158 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["ותנא", "תקנתא", "לרמאי", "קמ\"ל"]) ∧
    (remedy4158 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 5 = ["ורישא", "לאו", "תקנתא", "לרמאי", "הוא"]) ∧
    (remedy4158 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RemedyForTheSwindler
