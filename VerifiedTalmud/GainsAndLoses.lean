import VerifiedTalmud.Catalog
/-! 60b:1. Distance gained. The same on the other side. -/
namespace Talmud.GainsAndLoses
open Catalog

def words : List String := ["מה", "שנשכר", "הוא", "מפסיד:"]

abbrev net2999 (gain : Nat) : Int := (gain : Int) - gain

theorem textualCase  :
    ((words.drop 0).take 2 = ["מה", "שנשכר"]) ∧
    (net2999 5 = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 2 = ["הוא", "מפסיד:"]) ∧
    (net2999 10 = 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GainsAndLoses
