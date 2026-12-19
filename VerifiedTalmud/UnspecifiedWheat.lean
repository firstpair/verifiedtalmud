import VerifiedTalmud.Catalog
/-! 14b:1. The flag says whether white specified. White ones. -/
namespace Talmud.UnspecifiedWheat
open Catalog

def words : List String := ["לא", "סתמן", "צריכא", "למימר", "דמזבנינן", "ולא", "פירושן", "צריכא", "למימר", "דלא", "מזבנינן", "אלא", "סתמן", "דקאמר", "חיטי", "פירושן", "דקאמר", "חוורתא"]

abbrev sell3880 (white : Bool) : Bool := !white

theorem textualCase  :
    ((words.drop 12).take 3 = ["סתמן", "דקאמר", "חיטי"]) ∧
    (sell3880 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 3 = ["פירושן", "דקאמר", "חוורתא"]) ∧
    (sell3880 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UnspecifiedWheat
