import VerifiedTalmud.Catalog
/-! 28a:1. The flag says whether he has room. In the next paragraph. -/
namespace Talmud.HeHasRoom
open Catalog

def words : List String := ["דאית", "ליה", "רווחא:"]

abbrev canContinue2699 (room : Bool) : Bool := room

theorem textualCase  :
    ((words.drop 0).take 2 = ["דאית", "ליה"]) ∧
    (canContinue2699 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 1 = ["רווחא:"]) ∧
    (canContinue2699 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HeHasRoom
