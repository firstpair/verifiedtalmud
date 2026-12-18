import VerifiedTalmud.Catalog
/-! 42a:1. The flag says whether he intended the prohibited labor. Not. -/
namespace Talmud.PermittedWithoutIntent
open Catalog

def words : List String := ["מותר"]

abbrev permitted2779 (intended : Bool) : Bool := !intended

theorem textualCase  :
    ((words.drop 0).take 1 = ["מותר"]) ∧
    (permitted2779 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 0).take 1 = ["מותר"]) ∧
    (permitted2779 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PermittedWithoutIntent
