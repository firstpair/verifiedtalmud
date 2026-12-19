import VerifiedTalmud.Catalog
/-! 51a:1. Asked. The flag says whether death; heat for damages only. -/
namespace Talmud.HeatForDamagesNotDeath
open Catalog

def words : List String := ["לא", "משום", "דלית", "ביה", "הבלא", "אי", "הכי", "הוזק", "בו", "חייב", "הא", "לית", "ביה", "הבלא", "אמר", "ליה", "אין", "הבל", "למיתה", "ויש", "הבל", "לנזקין"]

abbrev heatCounts4629 (death : Bool) : Bool := !death

theorem textualCase  :
    ((words.drop 10).take 4 = ["הא", "לית", "ביה", "הבלא"]) ∧
    (heatCounts4629 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 16).take 6 = ["אין", "הבל", "למיתה", "ויש", "הבל", "לנזקין"]) ∧
    (heatCounts4629 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HeatForDamagesNotDeath
