import VerifiedTalmud.Catalog
/-! 90a:1. Husbands 0 and 1. Both. -/
namespace Talmud.PermittedToBoth
open Catalog

def words : List String := ["והלכתא", "מותרת", "לשניהם:"]

abbrev permitted2916 (husband : Nat) : Bool := husband < 2

theorem textualCase  :
    ((words.drop 0).take 1 = ["והלכתא"]) ∧
    (permitted2916 0 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 2 = ["מותרת", "לשניהם:"]) ∧
    (permitted2916 0 = true ∧ permitted2916 1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PermittedToBoth
