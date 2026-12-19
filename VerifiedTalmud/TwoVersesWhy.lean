import VerifiedTalmud.Catalog
/-! 112a:6. Asked. Why two verses? -/
namespace Talmud.TwoVersesWhy
open Catalog

def words : List String := ["וכי", "תימא", "התם", "נמי", "הכי", "הוא", "אם", "כן", "תרי", "קראי", "למה", "לי"]

abbrev needed4090 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 6 = ["וכי", "תימא", "התם", "נמי", "הכי", "הוא"]) ∧
    (needed4090 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 6 = ["אם", "כן", "תרי", "קראי", "למה", "לי"]) ∧
    (needed4090 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoVersesWhy
