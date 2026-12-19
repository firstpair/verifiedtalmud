import VerifiedTalmud.Catalog
/-! 12b:10. Declare. Accept. -/
namespace Talmud.KillerDeclinesHonor
open Catalog

def words : List String := ["מתני׳", "כיוצא", "בו", "רוצח", "שגלה", "לעיר", "מקלטו", "ורצו", "אנשי", "העיר", "לכבדו", "יאמר", "להם", "רוצח", "אני", "אמרו", "לו", "אף", "על", "פי", "כן", "יקבל", "מהן", "שנאמר", "(דברים", "יט,", "ד)", "וזה", "דבר", "הרוצח"]

abbrev declares5167 : Bool := true

theorem textualCase  :
    ((words.drop 11).take 4 = ["יאמר", "להם", "רוצח", "אני"]) ∧
    (declares5167 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 8 = ["אמרו", "לו", "אף", "על", "פי", "כן", "יקבל", "מהן"]) ∧
    (declares5167 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.KillerDeclinesHonor
