import VerifiedTalmud.Catalog
/-! 66a:11. For this proposed opening, take the speaker’s counterfactual response as an independent input. Even both grounds together do not overcome a refusal to say the information would have changed the vow. The warning concerns potential gossip about the man’s marriages and about his daughters. Count either as a relevant consideration, conditional on the response required in this example. -/
namespace Talmud.AnOpeningFromFamilyReputation
open Catalog

def words : List String := ["מתני׳", "פותחין", "לאדם", "בכבוד", "עצמו", "ובכבוד", "בניו", "אומרים", "לו", "אילו", "היית", "יודע", "שלמחר", "אומרין", "עליך", "כך", "היא", "ווסתו", "של", "פלוני", "מגרש", "את", "נשיו", "ועל", "בנותיך", "יהו", "אומרין", "בנות", "גרושות", "הן", "מה", "ראתה", "אמן", "של", "אלו", "להתגרש", "ואמר", "אילו", "הייתי", "יודע", "שכן", "לא", "הייתי", "נודר", "ה\"ז", "מותר"]


def opening (self children wouldAbstain : Bool) := (self || children) && wouldAbstain

theorem regret (a b : Bool) :
    ((words.drop 37).take 7 = ["אילו", "הייתי", "יודע", "שכן", "לא", "הייתי", "נודר"]) ∧
    (opening a b false = false ∧ (opening a b true = true ↔ a = true ∨ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem additional (a r : Bool) :
    ((words.drop 3).take 4 = ["בכבוד", "עצמו", "ובכבוד", "בניו"] ∧
     (words.drop 23).take 7 = ["ועל", "בנותיך", "יהו", "אומרין", "בנות", "גרושות", "הן"]) ∧
    (opening a true r ≠ opening a false r ↔ a = false ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases r <;> decide

end Talmud.AnOpeningFromFamilyReputation
