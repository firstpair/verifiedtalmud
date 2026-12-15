import VerifiedTalmud.Catalog
/-! 13b:1. The creatures fall silent during divine speech. The flag tracks whether that speech is issuing now. The converse clause makes a change of the divine speech state detectable in the creatures’ response. -/
namespace Talmud.AlternatingSpeechOfTheLivingCreatures
open Catalog

def words : List String := ["חיות", "אש", "ממללות", "במתניתא", "תנא", "עתים", "חשות", "עתים", "ממללות", "בשעה", "שהדיבור", "יוצא", "מפי", "הקב\"ה", "חשות", "ובשעה", "שאין", "הדיבור", "יוצא", "מפי", "הקב\"ה", "ממללות"]

abbrev speaking79 (divine : Bool) := !divine

theorem textualCase (d : Bool) :
    ((words.drop 5).take 4 = ["עתים", "חשות", "עתים", "ממללות"] ∧
     (words.drop 9).take 6 = ["בשעה", "שהדיבור", "יוצא", "מפי", "הקב\"ה", "חשות"]) ∧
    ((d && speaking79 d) = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (a b : Bool) :
    ((words.drop 15).take 7 = ["ובשעה", "שאין", "הדיבור", "יוצא", "מפי", "הקב\"ה", "ממללות"]) ∧
    (speaking79 a ≠ speaking79 b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.AlternatingSpeechOfTheLivingCreatures
