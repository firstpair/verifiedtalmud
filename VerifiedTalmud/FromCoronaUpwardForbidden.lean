import VerifiedTalmud.Catalog
/-! 13b:1. Yes. Forbidden. -/
namespace Talmud.FromCoronaUpwardForbidden
open Catalog

def words : List String := ["מעטרה", "ולמעלה", "אסור"]

abbrev forbidden4671 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["מעטרה"]) ∧
    (forbidden4671 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 2 = ["ולמעלה", "אסור"]) ∧
    (forbidden4671 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FromCoronaUpwardForbidden
