import VerifiedTalmud.Catalog
/-! 53a:1. Each flag says that the corresponding fall is inside the pit. The two demonstratives share the same location predicate. Both outside would give agreement but fail the explicit location requirement. This fragment supplies no independent damages ruling. -/
namespace Talmud.BothCasesInsideThePit
open Catalog

def words : List String := ["וזה", "וזה", "בבור"]

abbrev location75 (first second : Bool) := first = true ∧ second = true

theorem textualCase (x y : Bool) :
    ((words.drop 0).take 3 = ["וזה", "וזה", "בבור"]) ∧
    (location75 x y → x = y) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases y <;> decide

theorem consequence  :
    ((words.drop 0).take 3 = ["וזה", "וזה", "בבור"]) ∧
    (¬ location75 false false ∧ location75 true true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BothCasesInsideThePit
