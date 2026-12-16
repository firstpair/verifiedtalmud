import VerifiedTalmud.Catalog
/-! 41b:11. A single missed announcement can explain an error. Missing two lies outside this proposed allowance. In the alternative explanation the number of signals governs. Even beyond half the month, one missed signal remains admissible while two do not. -/
namespace Talmud.OneMissedNewMoonSignal
open Catalog

def words : List String := ["לעולם", "אימא", "לך", "ברובה", "נמי", "לא", "ידע", "ובשיפורא", "ידע", "בחד", "שיפורא", "אמר", "דטעי", "בתרי", "שיפורא", "לא", "אמר", "דטעי"]

abbrev plausible225 (signals : Nat) := signals ≤ 1

theorem textualCase  :
    ((words.drop 9).take 9 = ["בחד", "שיפורא", "אמר", "דטעי", "בתרי", "שיפורא", "לא", "אמר", "דטעי"]) ∧
    (plausible225 1 ∧ ¬ plausible225 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (month day n : Nat) :
    ((words.drop 3).take 4 = ["ברובה", "נמי", "לא", "ידע"] ∧
     (words.drop 7).take 2 = ["ובשיפורא", "ידע"]) ∧
    (month < 2 * day → n = 1 → plausible225 n ∧ ¬ plausible225 (n + 1)) := by
  refine ⟨by decide, ?_⟩
  unfold plausible225
  omega

end Talmud.OneMissedNewMoonSignal
