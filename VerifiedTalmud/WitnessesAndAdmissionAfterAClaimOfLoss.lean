import VerifiedTalmud.Catalog
/-! 63b:2. The three coordinates record principal, the added fifth and the guilt offering. Fix the sworn assertion of loss and vary how consumption becomes known. The passage attaches both additions to self-admission. Neither is listed for the witnesses’ case. -/
namespace Talmud.WitnessesAndAdmissionAfterAClaimOfLoss
open Catalog

def words : List String := ["תנן", "התם", "היכן", "פקדוני", "אמר", "ליה", "אבד", "משביעך", "אני", "ואמר", "אמן", "והעדים", "מעידים", "אותו", "שאכלו", "משלם", "את", "הקרן", "הודה", "על", "פי", "עצמו", "משלם", "קרן", "וחומש", "ואשם"]

abbrev duties107 (admits : Bool) := (true, admits, admits)

theorem textualCase (a : Bool) :
    ((words.drop 11).take 7 = ["והעדים", "מעידים", "אותו", "שאכלו", "משלם", "את", "הקרן"] ∧
     (words.drop 18).take 8 = ["הודה", "על", "פי", "עצמו", "משלם", "קרן", "וחומש", "ואשם"]) ∧
    ((duties107 a).1 = true ∧ (duties107 a).2.1 = (duties107 a).2.2) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    ((words.drop 15).take 3 = ["משלם", "את", "הקרן"] ∧
     (words.drop 18).take 8 = ["הודה", "על", "פי", "עצמו", "משלם", "קרן", "וחומש", "ואשם"]) ∧
    (((duties107 a).2.1 || (duties107 a).2.2) = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.WitnessesAndAdmissionAfterAClaimOfLoss
