import VerifiedTalmud.Catalog
/-! 6b:1. Test membership in the listed arrangements alone. Mixed pairs are outside the list. Test the reply specifically for a public thoroughfare and these arrangements. -/
namespace Talmud.PairedMarkersInAPublicDomain
open Catalog

def words : List String := ["לחי", "מכאן", "ולחי", "מכאן", "או", "קורה", "מכאן", "וקורה", "מכאן", "ונושא", "ונותן", "באמצע", "אמרו", "לו", "אין", "מערבין", "רשות", "הרבים", "בכך"]

inductive Marker where | post | beam deriving DecidableEq
open Marker
abbrev proposed (a b : Marker) := a == b
abbrev accepted (publicRoad : Bool) (a b : Marker) := proposed a b && !publicRoad

theorem textualCase  :
    ((words.drop 0).take 12 = ["לחי", "מכאן", "ולחי", "מכאן", "או", "קורה", "מכאן", "וקורה", "מכאן", "ונושא", "ונותן", "באמצע"]) ∧
    (proposed post post ∧ proposed beam beam ∧ proposed post beam = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 7 = ["אמרו", "לו", "אין", "מערבין", "רשות", "הרבים", "בכך"]) ∧
    (accepted true post post = false ∧ accepted true beam beam = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PairedMarkersInAPublicDomain
