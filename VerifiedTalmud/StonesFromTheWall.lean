import VerifiedTalmud.Catalog
/-! 118a:1. The flag says whether the garden owner accepted them. The wall owner cannot take them back. -/
namespace Talmud.StonesFromTheWall
open Catalog

def words : List String := ["הגיעוך", "אין", "שומעין", "לו", "משקבל", "עליו", "אמר", "לו", "הילך", "את", "יציאותיך", "ואני", "אטול", "את", "שלי", "אין", "שומעין", "לו"]

abbrev heard2863 (accepted : Bool) : Bool := !accepted

theorem textualCase  :
    ((words.drop 0).take 4 = ["הגיעוך", "אין", "שומעין", "לו"]) ∧
    (heard2863 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 14 = ["משקבל", "עליו", "אמר", "לו", "הילך", "את", "יציאותיך", "ואני", "אטול", "את", "שלי", "אין", "שומעין", "לו"]) ∧
    (heard2863 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.StonesFromTheWall
