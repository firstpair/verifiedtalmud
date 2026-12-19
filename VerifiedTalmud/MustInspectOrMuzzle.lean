import VerifiedTalmud.Catalog
/-! 34a:1. He must inspect them. He must muzzle them. -/
namespace Talmud.MustInspectOrMuzzle
open Catalog

def words : List String := ["שצריך", "לבדקן", "ואמרי", "לה", "מפני", "שצריך", "לחסמן"]

abbrev reasons3538 : Nat := 2

theorem textualCase  :
    ((words.drop 0).take 2 = ["שצריך", "לבדקן"]) ∧
    (reasons3538 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 5 = ["ואמרי", "לה", "מפני", "שצריך", "לחסמן"]) ∧
    (reasons3538 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MustInspectOrMuzzle
