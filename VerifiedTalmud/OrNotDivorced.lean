import VerifiedTalmud.Catalog
/-! 76b:1. Whether she is divorced or not. Not divorced. -/
namespace Talmud.OrNotDivorced
open Catalog

def words : List String := ["ואינה", "מגורשת"]

abbrev options2520 : List Bool := [true,false]

theorem textualCase  :
    ((words.drop 0).take 1 = ["ואינה"]) ∧
    (options2520.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 1 = ["מגורשת"]) ∧
    (options2520.contains false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OrNotDivorced
