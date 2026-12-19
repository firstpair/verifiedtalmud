import VerifiedTalmud.Catalog
/-! 6a:1. Different. Its mitzva. -/
namespace Talmud.DiverseKindsMitzva
open Catalog

def words : List String := ["מה", "לכלאים", "שמצותו", "בכך"]

abbrev mitzva4281 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["מה", "לכלאים"]) ∧
    (mitzva4281 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 2 = ["שמצותו", "בכך"]) ∧
    (mitzva4281 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DiverseKindsMitzva
