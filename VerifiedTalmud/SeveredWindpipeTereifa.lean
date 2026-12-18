import VerifiedTalmud.Catalog
/-! 32b:1. The flag says whether the windpipe is severed. Tereifa. -/
namespace Talmud.SeveredWindpipeTereifa
open Catalog

def words : List String := ["נקובת", "הוושט", "ופסוקת", "הגרגרת"]

abbrev tereifa3413 (severed : Bool) : Bool := severed

theorem textualCase  :
    ((words.drop 0).take 2 = ["נקובת", "הוושט"]) ∧
    (tereifa3413 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 2 = ["ופסוקת", "הגרגרת"]) ∧
    (tereifa3413 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SeveredWindpipeTereifa
