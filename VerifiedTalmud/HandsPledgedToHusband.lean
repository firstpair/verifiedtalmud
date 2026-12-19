import VerifiedTalmud.Catalog
/-! 85b:7. Asked. Pledged. -/
namespace Talmud.HandsPledgedToHusband
open Catalog

def words : List String := ["וכי", "אמרה", "הכי", "קדשה", "והא", "משעבדן", "ידיה", "לבעל", "דאמרה", "לכי", "מגרשה", "השתא", "מיהת", "לא", "מגרשה", "וממאי", "דכי", "אמרה", "הכי", "מהניא"]

abbrev effective5428 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 4 = ["וכי", "אמרה", "הכי", "קדשה"]) ∧
    (effective5428 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 4 = ["והא", "משעבדן", "ידיה", "לבעל"]) ∧
    (effective5428 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HandsPledgedToHusband
