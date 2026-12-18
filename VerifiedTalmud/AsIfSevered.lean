import VerifiedTalmud.Catalog
/-! 7a:10. The flag says whether the part held counts as severed. Without it, no acquisition. -/
namespace Talmud.AsIfSevered
open Catalog

def words : List String := ["דכמאן", "דפסיק", "דמי", "וקני"]

abbrev acquires2493 (asIfSevered : Bool) : Bool := asIfSevered

theorem textualCase  :
    ((words.drop 0).take 3 = ["דכמאן", "דפסיק", "דמי"]) ∧
    (acquires2493 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 1 = ["וקני"]) ∧
    (acquires2493 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AsIfSevered
