import VerifiedTalmud.Catalog
/-! 32a:3. In the agreed case of the red heifer, intentional concurrent work disqualifies. Holding other requirements fixed, an unintended cut leaves fitness unchanged. -/
namespace Talmud.DeliberateAndIncidentalGourd
open Catalog

def words : List String := ["חתך", "דלעת", "עמה", "דברי", "הכל", "פסולה", "נחתכה", "דלעת", "עמה", "דברי", "הכל", "כשרה:"]

abbrev fit574 (gourdCut intended : Bool) := !(gourdCut && intended)

theorem textualCase  :
    ((words.drop 0).take 6 = ["חתך", "דלעת", "עמה", "דברי", "הכל", "פסולה"]) ∧
    (fit574 true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    ((words.drop 6).take 6 = ["נחתכה", "דלעת", "עמה", "דברי", "הכל", "כשרה:"]) ∧
    (fit574 c false = fit574 false false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.DeliberateAndIncidentalGourd
