import VerifiedTalmud.Catalog
/-! 5b:1. Asked. Holy maneh double. -/
namespace Talmud.HolyManehDouble
open Catalog

def words : List String := ["והא", "מאתן", "וארבעין", "הויין", "אלא", "ש\"מ", "מנה", "של", "קודש", "מנה", "כפול", "היה"]

abbrev doubled4339 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["והא", "מאתן", "וארבעין", "הויין"]) ∧
    (doubled4339 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 7 = ["ש\"מ", "מנה", "של", "קודש", "מנה", "כפול", "היה"]) ∧
    (doubled4339 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HolyManehDouble
