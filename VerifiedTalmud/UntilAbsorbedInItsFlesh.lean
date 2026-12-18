import VerifiedTalmud.Catalog
/-! 97b:1. The flag says whether it absorbed. In its meat. -/
namespace Talmud.UntilAbsorbedInItsFlesh
open Catalog

def words : List String := ["עד", "שיבלע", "בבשרה"]

abbrev affected3267 (absorbed : Bool) : Bool := absorbed

theorem textualCase  :
    ((words.drop 0).take 2 = ["עד", "שיבלע"]) ∧
    (affected3267 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 1 = ["בבשרה"]) ∧
    (affected3267 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UntilAbsorbedInItsFlesh
