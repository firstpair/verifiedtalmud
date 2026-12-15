import VerifiedTalmud.Catalog
/-! 6b:4. Model the proposed daily violation after the deadline. Leave the numbered identity of Rav Kahana undecided. The argument about what the tanna should have included assumes that the list seeks additional prohibitions. Take one initial day and n further days. -/
namespace Talmud.KahanasDefenseOfTheDailyObjection
open Catalog

def words : List String := ["והאי", "מאי", "תיובתיה", "אמר", "רב", "כהנא", "מאן", "דקא", "מותיב", "שפיר", "קא", "מותיב", "מכדי", "תנא", "אלאוי", "קא", "מהדר", "ליתני", "בכל", "יום", "ויום", "עובר", "בבל", "תאחר"]

abbrev single (days : Nat) := min days 1
abbrev extra (days : Nat) := days - single days

theorem textualCase (n : Nat) :
    ((words.drop 3).take 9 = ["אמר", "רב", "כהנא", "מאן", "דקא", "מותיב", "שפיר", "קא", "מותיב"] ∧
     (words.drop 17).take 7 = ["ליתני", "בכל", "יום", "ויום", "עובר", "בבל", "תאחר"]) ∧
    (extra n > 0 ↔ n ≥ 2) := by
  refine ⟨by decide, ?_⟩
  unfold extra single
  omega

theorem consequence (n : Nat) :
    ((words.drop 12).take 5 = ["מכדי", "תנא", "אלאוי", "קא", "מהדר"] ∧
     (words.drop 17).take 7 = ["ליתני", "בכל", "יום", "ויום", "עובר", "בבל", "תאחר"]) ∧
    (extra (n+1) = n) := by
  refine ⟨by decide, ?_⟩
  unfold extra single
  omega

end Talmud.KahanasDefenseOfTheDailyObjection
