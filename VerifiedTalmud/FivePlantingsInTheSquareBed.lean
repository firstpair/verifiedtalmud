import VerifiedTalmud.Catalog
/-! 39b:1. Six handbreadths on each side give thirty-six square handbreadths. The model assumes the separation required by the edition. Four compass labels distinguish the sides and one site is central. These are locations, without specifying a width for each planting. -/
namespace Talmud.FivePlantingsInTheSquareBed
open Catalog

def words : List String := ["ערוגה", "שהיא", "ששה", "על", "ששה", "טפחים", "זורעין", "בתוכה", "חמשה", "זרעונין", "ארבע", "על", "ארבע", "רוחות", "הערוגה", "ואחת", "באמצע", "מהו", "דתימא", "הני", "מילי", "בזרעין", "אבל", "בירקות", "לא", "קמ\"ל"]

abbrev bedArea (side : Nat) := side * side
abbrev positions := ["north","south","east","west","center"]

theorem textualCase  :
    ((words.drop 0).take 6 = ["ערוגה", "שהיא", "ששה", "על", "ששה", "טפחים"]) ∧
    (bedArea 6 = 36) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 7 = ["ארבע", "על", "ארבע", "רוחות", "הערוגה", "ואחת", "באמצע"]) ∧
    (positions.Nodup ∧ positions.length = 5 ∧ positions.drop 4 = ["center"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FivePlantingsInTheSquareBed
