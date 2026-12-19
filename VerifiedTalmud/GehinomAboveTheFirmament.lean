import VerifiedTalmud.Catalog
/-! 32b:5. Teaches. Above the firmament. -/
namespace Talmud.GehinomAboveTheFirmament
open Catalog

def words : List String := ["תנא", "דבי", "אליהו", "גיהנם", "למעלה", "מן", "הרקיע", "וי\"א", "לאחורי", "הרי", "חשך"]

abbrev above4373 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["תנא", "דבי", "אליהו"]) ∧
    (above4373 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 4 = ["גיהנם", "למעלה", "מן", "הרקיע"]) ∧
    (above4373 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GehinomAboveTheFirmament
