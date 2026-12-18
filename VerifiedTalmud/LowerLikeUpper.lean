import VerifiedTalmud.Catalog
/-! 10b:1. The flag says whether there is direct contact. Like the upper one. -/
namespace Talmud.LowerLikeUpper
open Catalog

def words : List String := ["לטמא", "משכב", "תחתון", "כעליון"]

abbrev impure2878 (contact : Bool) : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["לטמא", "משכב", "תחתון"]) ∧
    (impure2878 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 1 = ["כעליון"]) ∧
    (impure2878 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LowerLikeUpper
