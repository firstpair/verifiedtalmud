import VerifiedTalmud.Catalog
/-! 27a:3. Inferred. Where does he stand? -/
namespace Talmud.ExceptImpliesElsewhere
open Catalog

def words : List String := ["מדקאמר", "אפי'", "במקום", "שנאמר", "בו", "חוץ", "מכלל", "דלאו", "הכא", "קאי", "היכא", "קאי"]

abbrev asked4195 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 6 = ["מדקאמר", "אפי'", "במקום", "שנאמר", "בו", "חוץ"]) ∧
    (asked4195 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 6 = ["מכלל", "דלאו", "הכא", "קאי", "היכא", "קאי"]) ∧
    (asked4195 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ExceptImpliesElsewhere
