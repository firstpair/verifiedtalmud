import VerifiedTalmud.Catalog
/-! 106a:1. Disqualified. Invalid. -/
namespace Talmud.DepositDisqualifies
open Catalog

def words : List String := ["בפקדון", "פסול", "לעדות"]

abbrev valid3836 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 1 = ["בפקדון"]) ∧
    (valid3836 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 2 = ["פסול", "לעדות"]) ∧
    (valid3836 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DepositDisqualifies
