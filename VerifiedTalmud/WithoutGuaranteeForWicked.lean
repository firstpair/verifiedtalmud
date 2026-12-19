import VerifiedTalmud.Catalog
/-! 45a:3. Borrows. Without guarantee. -/
namespace Talmud.WithoutGuaranteeForWicked
open Catalog

def words : List String := ["סוף", "סוף", "לגבי", "אידך", "נמי", "לוה", "רשע", "ולא", "ישלם", "הוא", "דאמר", "להכי", "זביני", "לך", "שלא", "באחריות"]

abbrev guarantee5129 : Bool := false

theorem textualCase  :
    ((words.drop 5).take 4 = ["לוה", "רשע", "ולא", "ישלם"]) ∧
    (guarantee5129 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 5 = ["להכי", "זביני", "לך", "שלא", "באחריות"]) ∧
    (guarantee5129 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WithoutGuaranteeForWicked
