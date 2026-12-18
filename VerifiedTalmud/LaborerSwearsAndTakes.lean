import VerifiedTalmud.Catalog
/-! 103a:1. The flag says whether he claims on time. Swears and takes. -/
namespace Talmud.LaborerSwearsAndTakes
open Catalog

def words : List String := ["שכיר", "בזמנו", "נשבע", "ונוטל"]

abbrev swears2888 (onTime : Bool) : Bool := onTime

theorem textualCase  :
    ((words.drop 0).take 2 = ["שכיר", "בזמנו"]) ∧
    (swears2888 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 2 = ["נשבע", "ונוטל"]) ∧
    (swears2888 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LaborerSwearsAndTakes
