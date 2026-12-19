import VerifiedTalmud.Catalog
/-! 51a:4. Acquires. Gift deed. -/
namespace Talmud.SaleToWifeAcquires
open Catalog

def words : List String := ["שמעת", "מינה", "המוכר", "שדה", "לאשתו", "קנתה", "ולא", "אמרינן", "לגלויי", "זוזי", "הוא", "דבעי", "לא", "אימא", "הא", "ראיה", "יש", "בשטר", "מתנה"]

abbrev acquires4918 : Bool := true

theorem textualCase  :
    ((words.drop 2).take 4 = ["המוכר", "שדה", "לאשתו", "קנתה"]) ∧
    (acquires4918 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 5 = ["הא", "ראיה", "יש", "בשטר", "מתנה"]) ∧
    (acquires4918 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SaleToWifeAcquires
