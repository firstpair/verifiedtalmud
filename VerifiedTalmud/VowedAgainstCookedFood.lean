import VerifiedTalmud.Catalog
/-! 49a:6. The flag says whether he vowed against cooked food. The Gemara asks. -/
namespace Talmud.VowedAgainstCookedFood
open Catalog

def words : List String := ["קונם", "תבשיל", "כו':", "והא", "מתבשיל", "נדר"]

abbrev thickForbidden3100 (vowedCooked : Bool) : Bool := vowedCooked

theorem textualCase  :
    ((words.drop 0).take 3 = ["קונם", "תבשיל", "כו':"]) ∧
    (thickForbidden3100 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 3 = ["והא", "מתבשיל", "נדר"]) ∧
    (thickForbidden3100 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.VowedAgainstCookedFood
