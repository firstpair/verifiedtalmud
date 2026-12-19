import VerifiedTalmud.Catalog
/-! 33a:1. Named. Of place. -/
namespace Talmud.JudgesOfPlace
open Catalog

def words : List String := ["פלוני", "ופלוני", "הדיינין", "שבמקום", "פלוני"]

abbrev named5356 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["פלוני", "ופלוני"]) ∧
    (named5356 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 3 = ["הדיינין", "שבמקום", "פלוני"]) ∧
    (named5356 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JudgesOfPlace
