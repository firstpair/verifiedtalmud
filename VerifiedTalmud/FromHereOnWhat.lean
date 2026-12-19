import VerifiedTalmud.Catalog
/-! 123a:8. Asked. Asked. -/
namespace Talmud.FromHereOnWhat
open Catalog

def words : List String := ["גמ׳", "מכאן", "ואילך", "מאי"]

abbrev asked3743 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["גמ׳", "מכאן", "ואילך"]) ∧
    (asked3743 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 1 = ["מאי"]) ∧
    (asked3743 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FromHereOnWhat
