import VerifiedTalmud.Catalog
/-! 82a:1. Treat the two lead times as alternatives, without choosing between the later explanations of their application. The text first negates imposing affliction and then introduces training with an explicit purpose. -/
namespace Talmud.TrainingBeforeTheFullFast
open Catalog

def words : List String := ["מתני׳", "התינוקות", "אין", "מענין", "אותן", "ביוה\"כ", "אבל", "מחנכין", "אותן", "לפני", "שנה", "ולפני", "שנתיים", "בשביל", "שיהיו", "רגילין", "במצות"]

abbrev training69 (lead : Nat) := lead = 1 ∨ lead = 2

theorem textualCase (n : Nat) :
    ((words.drop 6).take 7 = ["אבל", "מחנכין", "אותן", "לפני", "שנה", "ולפני", "שנתיים"]) ∧
    (training69 n ↔ 0 < n ∧ n ≤ 2) := by
  refine ⟨by decide, ?_⟩
  unfold training69
  omega

theorem consequence  :
    ((words.drop 1).take 8 = ["התינוקות", "אין", "מענין", "אותן", "ביוה\"כ", "אבל", "מחנכין", "אותן"] ∧
     (words.drop 13).take 4 = ["בשביל", "שיהיו", "רגילין", "במצות"]) ∧
    (words.idxOf "אין" < words.idxOf "מענין" ∧ words.idxOf "מענין" < words.idxOf "אבל" ∧ words.idxOf "אבל" < words.idxOf "מחנכין" ∧ words.idxOf "מחנכין" < words.idxOf "בשביל" ∧ words.getLast? = some "במצות") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TrainingBeforeTheFullFast
