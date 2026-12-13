import VerifiedTalmud.Catalog
/-! 51a:6. Number the three proposed groups in textual order from zero. The two thresholds distinguish all three possibilities. The three proposed accounts rule out inferring entitlement to tithes while withholding the lineage inference. -/
namespace Talmud.PlatformServiceAndTheTwoInferences
open Catalog

def words : List String := ["מאן", "דאמר", "עבדים", "היו", "קסבר", "אין", "מעלין", "מדוכן", "ליוחסין", "ולא", "למעשר", "ומאן", "דאמר", "ישראל", "היו", "קסבר", "מעלין", "מדוכן", "ליוחסין", "אבל", "לא", "למעשר", "ומאן", "דאמר", "לוים", "היו", "קסבר", "מעלין", "מדוכן", "בין", "ליוחסין", "בין", "למעשר"]

def inferences (rank : Nat) := (decide (1 ≤ rank), decide (2 ≤ rank))

theorem textualCase (a b : Nat) :
    ((words.drop 2).take 2 = ["עבדים", "היו"] ∧
     (words.drop 13).take 2 = ["ישראל", "היו"] ∧
     (words.drop 24).take 2 = ["לוים", "היו"]) ∧
    (a ≤ 2 → b ≤ 2 → inferences a = inferences b → a = b) := by
  refine ⟨by decide, ?_⟩
  simp [inferences]; omega

theorem consequence (n : Nat) :
    ((words.drop 5).take 6 = ["אין", "מעלין", "מדוכן", "ליוחסין", "ולא", "למעשר"] ∧
     (words.drop 16).take 6 = ["מעלין", "מדוכן", "ליוחסין", "אבל", "לא", "למעשר"] ∧
     (words.drop 29).take 4 = ["בין", "ליוחסין", "בין", "למעשר"]) ∧
    (inferences n ≠ (false, true)) := by
  refine ⟨by decide, ?_⟩
  simp [inferences]; omega

end Talmud.PlatformServiceAndTheTwoInferences
