import VerifiedTalmud.Catalog
/-! 7b:19. The value. No difficulty. -/
namespace Talmud.DivideTheValue
open Catalog

def words : List String := ["ויחלוקו", "נמי", "דאמרן", "לדמי", "דאי", "לא", "תימא", "הכי", "שנים", "אוחזין", "בטלית", "הכי", "נמי", "דפלגי", "הא", "אפסדוה", "הא", "לא", "קשיא"]

abbrev value4498 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["ויחלוקו", "נמי", "דאמרן", "לדמי"]) ∧
    (value4498 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 5 = ["הא", "אפסדוה", "הא", "לא", "קשיא"]) ∧
    (value4498 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DivideTheValue
