import VerifiedTalmud.Catalog
/-! 95b:1. The flag says whether there is danger. Covers them and goes. -/
namespace Talmud.CoverAndGoOn
open Catalog

def words : List String := ["ובסכנה", "מכסן", "והולך", "לו"]

abbrev waits2748 (danger : Bool) : Bool := !danger

theorem textualCase  :
    ((words.drop 0).take 1 = ["ובסכנה"]) ∧
    (waits2748 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 3 = ["מכסן", "והולך", "לו"]) ∧
    (waits2748 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CoverAndGoOn
