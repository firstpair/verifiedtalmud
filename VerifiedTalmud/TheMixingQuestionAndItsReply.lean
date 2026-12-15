import VerifiedTalmud.Catalog
/-! 52b:17. The opening formulation contrasts the two participles. The aligned commentary names Rav, whose name is absent from the Hebrew fragment. The proposed alternative reappears after the reply formula. The fragment ends before the reason is completed. -/
namespace Talmud.TheMixingQuestionAndItsReply
open Catalog

def words : List String := ["ולמאן", "דאמר", "מנסך", "מ\"ט", "לא", "אמר", "מערב", "אמר", "לך", "מערב"]

abbrev alternative := words[6]?

theorem textualCase  :
    ((words.drop 0).take 3 = ["ולמאן", "דאמר", "מנסך"] ∧
     (words.drop 3).take 4 = ["מ\"ט", "לא", "אמר", "מערב"]) ∧
    (words[2]? = some "מנסך" ∧ alternative = some "מערב") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 3 = ["אמר", "לך", "מערב"]) ∧
    (words.getLast? = alternative ∧ words.count "מערב" = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheMixingQuestionAndItsReply
