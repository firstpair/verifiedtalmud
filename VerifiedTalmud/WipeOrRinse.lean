import VerifiedTalmud.Catalog
/-! 104b:14. Wipe. Rinse. -/
namespace Talmud.WipeOrRinse
open Catalog

def words : List String := ["תניא", "בית", "שמאי", "אומרים", "מקנח", "ובית", "הלל", "אומרים", "מדיח", "מאי", "מקנח", "ומאי", "מדיח"]

abbrev act3417 (hillel : Bool) : String := if hillel then "rinse" else "wipe"

theorem textualCase  :
    ((words.drop 0).take 5 = ["תניא", "בית", "שמאי", "אומרים", "מקנח"]) ∧
    (act3417 false = "wipe") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 4 = ["ובית", "הלל", "אומרים", "מדיח"]) ∧
    (act3417 true = "rinse") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WipeOrRinse
