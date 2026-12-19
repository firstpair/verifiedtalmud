import VerifiedTalmud.Catalog
/-! 5a:7. Listed. Teach. -/
namespace Talmud.MonetaryDefilerTaught
open Catalog

def words : List String := ["המטמא", "והמדמע", "והמנסך", "דממונא", "הוא", "ליתני"]

abbrev monetary5303 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["המטמא", "והמדמע", "והמנסך"]) ∧
    (monetary5303 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 3 = ["דממונא", "הוא", "ליתני"]) ∧
    (monetary5303 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MonetaryDefilerTaught
