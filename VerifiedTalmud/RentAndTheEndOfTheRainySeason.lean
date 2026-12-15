import VerifiedTalmud.Catalog
/-! 7b:5–6. Use the expectation of shelter throughout the rains. Ending before winter already fails regardless of later rain. Even granting coverage of winter, the opposing argument points to rain still common at the proposed end. -/
namespace Talmud.RentAndTheEndOfTheRainySeason
open Catalog

def paragraph5 : List String := ["ואימא", "תשרי", "סתם", "כי", "אגר", "איניש", "ביתא", "לכולהו", "ימות", "הגשמים", "אגר"]
def paragraph6 : List String := ["ותנא", "קמא", "דברייתא", "ותנא", "דידן", "בניסן", "נמי", "מישכח", "שכיח", "קיטרי:"]

def words : List String := paragraph5 ++ paragraph6
abbrev fitsTerm (coversWinter lingeringRain : Bool) := coversWinter && !lingeringRain

theorem textualCase (r : Bool) :
    ((words.drop 0).take 11 = ["ואימא", "תשרי", "סתם", "כי", "אגר", "איניש", "ביתא", "לכולהו", "ימות", "הגשמים", "אגר"]) ∧
    (fitsTerm false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    ((words.drop 16).take 5 = ["בניסן", "נמי", "מישכח", "שכיח", "קיטרי:"]) ∧
    (fitsTerm true r ≠ fitsTerm true false ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.RentAndTheEndOfTheRainySeason
