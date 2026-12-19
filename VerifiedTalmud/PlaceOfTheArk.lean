import VerifiedTalmud.Catalog
/-! 52b:16. The ark’s place. As if between. -/
namespace Talmud.PlaceOfTheArk
open Catalog

def words : List String := ["לעולם", "במקדש", "שני", "ומאי", "הגיע", "לארון", "מקום", "ארון", "והא", "קתני", "נתן", "את", "המחתה", "לבין", "שני", "הבדים", "אימא", "כבין", "שני", "הבדים"]

abbrev secondTemple3889 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 8 = ["לעולם", "במקדש", "שני", "ומאי", "הגיע", "לארון", "מקום", "ארון"]) ∧
    (secondTemple3889 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 16).take 4 = ["אימא", "כבין", "שני", "הבדים"]) ∧
    (secondTemple3889 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PlaceOfTheArk
