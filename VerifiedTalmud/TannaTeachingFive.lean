import VerifiedTalmud.Catalog
/-! 26a:15. Asked. Teaches five. -/
namespace Talmud.TannaTeachingFive
open Catalog

def words : List String := ["ואי", "משכחת", "תנא", "דתני", "חמש"]

abbrev five5185 : Nat := 5

theorem textualCase  :
    ((words.drop 0).take 2 = ["ואי", "משכחת"]) ∧
    (five5185 = 5) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 3 = ["תנא", "דתני", "חמש"]) ∧
    (five5185 = 5) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TannaTeachingFive
