import VerifiedTalmud.Catalog
/-! 3a:1. Yes. You. -/
namespace Talmud.HiddenFromYou
open Catalog

def words : List String := ["דאיצטנע", "מינך"]

abbrev hidden3835 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["דאיצטנע"]) ∧
    (hidden3835 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 1 = ["מינך"]) ∧
    (hidden3835 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HiddenFromYou
