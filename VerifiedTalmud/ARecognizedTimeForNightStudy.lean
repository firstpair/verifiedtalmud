import VerifiedTalmud.Catalog
/-! 43b:14. The passage concerns a scholar going out alone at night. Only this ground for suspicion is modeled. A fixed time makes the destination evident even for a solitary night journey. -/
namespace Talmud.ARecognizedTimeForNightStudy
open Catalog

def words : List String := ["ואל", "יצא", "יחידי", "בלילה", "משום", "חשדא", "ולא", "אמרן", "אלא", "דלא", "קביע", "ליה", "עידנא", "אבל", "קביע", "ליה", "עידנא", "מידע", "ידיע", "דלעידניה", "קא", "אזיל"]

abbrev suspicion140 (alone night fixedTime : Bool) := alone && night && !fixedTime

theorem textualCase (a n : Bool) :
    ((words.drop 0).take 6 = ["ואל", "יצא", "יחידי", "בלילה", "משום", "חשדא"] ∧
     (words.drop 9).take 4 = ["דלא", "קביע", "ליה", "עידנא"]) ∧
    (suspicion140 a n false = true ↔ a = true ∧ n = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases n <;> decide

theorem consequence (f : Bool) :
    ((words.drop 13).take 9 = ["אבל", "קביע", "ליה", "עידנא", "מידע", "ידיע", "דלעידניה", "קא", "אזיל"]) ∧
    (suspicion140 true true f = false ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.ARecognizedTimeForNightStudy
