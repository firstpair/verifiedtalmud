import VerifiedTalmud.Catalog
/-! 109b:7–8. Rank speech, bodily action and sacrificial service as zero, one and two. Two hypothetical cutoffs agree on the highest case and diverge on bowing. The action and speech thresholds still agree on both bodily cases. Their divergence on speech explains the need for the third report. -/
namespace Talmud.WhyThreeIdolatryCasesAreNeeded
open Catalog

def paragraph7 : List String := ["ואי", "אשמעינן", "שחיטה", "משום", "דעבד", "ליה", "עבודה", "אבל", "השתחוה", "דלא", "עבד", "ליה", "עבודה", "אימא", "לא", "צריכא"]
def paragraph8 : List String := ["ואי", "אשמעינן", "השתחואה", "משום", "דעביד", "ליה", "מעשה", "אבל", "הודה", "דדיבורא", "בעלמא", "אימא", "לא", "צריכא:"]

def words : List String := paragraph7 ++ paragraph8
abbrev covers141 (minimum caseLevel : Nat) := minimum ≤ caseLevel

theorem textualCase  :
    ((words.drop 2).take 5 = ["שחיטה", "משום", "דעבד", "ליה", "עבודה"] ∧
     (words.drop 7).take 6 = ["אבל", "השתחוה", "דלא", "עבד", "ליה", "עבודה"]) ∧
    (covers141 2 2 ∧ covers141 1 2 ∧ ¬ covers141 2 1 ∧ covers141 1 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 18).take 5 = ["השתחואה", "משום", "דעביד", "ליה", "מעשה"] ∧
     (words.drop 23).take 4 = ["אבל", "הודה", "דדיבורא", "בעלמא"]) ∧
    (covers141 1 2 ∧ covers141 0 2 ∧ covers141 1 1 ∧ covers141 0 1 ∧ ¬ covers141 1 0 ∧ covers141 0 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhyThreeIdolatryCasesAreNeeded
