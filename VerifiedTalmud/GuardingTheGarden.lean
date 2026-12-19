import VerifiedTalmud.Catalog
/-! 90a:1. Yes. The garden. -/
namespace Talmud.GuardingTheGarden
open Catalog

def words : List String := ["לנטורי", "תרביצא", "הוא", "דעבידא"]

abbrev guard4508 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["לנטורי"]) ∧
    (guard4508 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 3 = ["תרביצא", "הוא", "דעבידא"]) ∧
    (guard4508 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GuardingTheGarden
