import VerifiedTalmud.Catalog
/-! 91b:1. The flag says whether it is humiliation rather than injury. Permitted. -/
namespace Talmud.InjuringOneself
open Catalog

def words : List String := ["וקתני", "החובל", "בעצמו", "אע\"פ", "שאינו", "רשאי", "פטור", "הכי", "קאמר", "ליה", "לא", "מבעיא", "בושת", "דאדם", "רשאי", "לבייש", "את", "עצמו", "אלא", "אפי'", "חבלה", "דאין", "אדם", "רשאי", "לחבל", "בעצמו", "אחרים", "שחבלו", "בו", "חייבין"]

abbrev permitted2907 (shame : Bool) : Bool := shame

theorem textualCase  :
    ((words.drop 1).take 6 = ["החובל", "בעצמו", "אע\"פ", "שאינו", "רשאי", "פטור"]) ∧
    (permitted2907 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 8 = ["לא", "מבעיא", "בושת", "דאדם", "רשאי", "לבייש", "את", "עצמו"]) ∧
    (permitted2907 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.InjuringOneself
