import VerifiedTalmud.Catalog
/-! 111a:18. Hold the later offering outside fixed. For the two pinching cases the location of the first act determines liability for the later one. Inside, slaughter gives the opposite result to pinching. The fourth case on 111b completes the reversal outside. The result concerns liability for the later offering only. -/
namespace Talmud.TheBirdOfferingAndTheOuterAct
open Catalog

def words : List String := ["מתני׳", "המולק", "את", "העוף", "בפנים", "והעלה", "בחוץ", "חייב", "מלק", "בחוץ", "והעלה", "בחוץ", "פטור", "השוחט", "את", "העוף", "בפנים", "והעלה", "בחוץ", "פטור"]

abbrev liable985 (pinch inside : Bool) := pinch == inside

theorem textualCase (i : Bool) :
    ((words.drop 1).take 7 = ["המולק", "את", "העוף", "בפנים", "והעלה", "בחוץ", "חייב"] ∧
     (words.drop 8).take 5 = ["מלק", "בחוץ", "והעלה", "בחוץ", "פטור"]) ∧
    (liable985 true i = true ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (i : Bool) :
    ((words.drop 13).take 7 = ["השוחט", "את", "העוף", "בפנים", "והעלה", "בחוץ", "פטור"]) ∧
    (liable985 false true = false ∧ liable985 false i ≠ liable985 true i) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.TheBirdOfferingAndTheOuterAct
