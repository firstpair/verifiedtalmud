import VerifiedTalmud.Catalog
/-! 6b:1. He makes them. Not for a public domain. -/
namespace Talmud.TwoHousesAcrossThePublic
open Catalog

def words : List String := ["מי", "שהיו", "לו", "שני", "בתים", "משני", "צידי", "רה\"ר", "עושה", "לחי", "מכאן", "ולחי", "מכאן", "או", "קורה", "מכאן", "וקורה", "מכאן", "ונושא", "ונותן", "באמצע", "אמרו", "לו", "אין", "מערבין", "רשות", "הרבים", "בכך"]

abbrev allowed3883 : Bool := false

theorem textualCase  :
    ((words.drop 8).take 5 = ["עושה", "לחי", "מכאן", "ולחי", "מכאן"]) ∧
    (allowed3883 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 21).take 7 = ["אמרו", "לו", "אין", "מערבין", "רשות", "הרבים", "בכך"]) ∧
    (allowed3883 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoHousesAcrossThePublic
