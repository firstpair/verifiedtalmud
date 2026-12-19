import VerifiedTalmud.Catalog
/-! 93b:2. Not broken. Not quenched. -/
namespace Talmud.BruisedReedDimFlax
open Catalog

def words : List String := ["לא", "הכי", "קאמרי", "לך", "(ישעיהו", "מב,", "ג)", "קנה", "רצוץ", "לא", "ישבור", "ופשתה", "כהה", "לא", "יכבנה"]

abbrev breaks4871 : Bool := false

theorem textualCase  :
    ((words.drop 7).take 4 = ["קנה", "רצוץ", "לא", "ישבור"]) ∧
    (breaks4871 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 4 = ["ופשתה", "כהה", "לא", "יכבנה"]) ∧
    (breaks4871 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BruisedReedDimFlax
