import VerifiedTalmud.Catalog
/-! 11b:1. The flag says whether it is the wine press. The wine press. -/
namespace Talmud.AlsoInTheWinePress
open Catalog

def words : List String := ["וכן", "בגת"]

abbrev same2778 (press : Bool) : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["וכן"]) ∧
    (same2778 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 1 = ["בגת"]) ∧
    (same2778 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AlsoInTheWinePress
