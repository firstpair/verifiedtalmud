import VerifiedTalmud.Catalog
/-! 8b:1. A great mitzva. Great. -/
namespace Talmud.RedeemingCaptives
open Catalog

def words : List String := ["פדיון", "שבוים", "מצוה", "רבה", "היא"]

abbrev great3591 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["פדיון", "שבוים"]) ∧
    (great3591 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 3 = ["מצוה", "רבה", "היא"]) ∧
    (great3591 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RedeemingCaptives
