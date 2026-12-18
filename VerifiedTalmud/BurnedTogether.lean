import VerifiedTalmud.Catalog
/-! 15b:1. The flag says whether one follows Beit Hillel. They may. -/
namespace Talmud.BurnedTogether
open Catalog

def words : List String := ["הפיגול", "והנותר", "והטמא", "בית", "שמאי", "אומרים", "אין", "נשרפין", "כאחת", "וב\"ה", "אומרים", "נשרפין", "כאחת"]

abbrev together2767 (hillel : Bool) : Bool := hillel

theorem textualCase  :
    ((words.drop 0).take 9 = ["הפיגול", "והנותר", "והטמא", "בית", "שמאי", "אומרים", "אין", "נשרפין", "כאחת"]) ∧
    (together2767 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 4 = ["וב\"ה", "אומרים", "נשרפין", "כאחת"]) ∧
    (together2767 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BurnedTogether
