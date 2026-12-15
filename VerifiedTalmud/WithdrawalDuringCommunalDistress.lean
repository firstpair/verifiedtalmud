import VerifiedTalmud.Catalog
/-! 11a:5. Interpret the warning as conditional on both shared distress and an individual’s withdrawal. The conclusion records the exclusion expressed in their words, without asserting what subsequently happens. -/
namespace Talmud.WithdrawalDuringCommunalDistress
open Catalog

def words : List String := ["תנו", "רבנן", "בזמן", "שישראל", "שרויין", "בצער", "ופירש", "אחד", "מהן", "באין", "שני", "מלאכי", "השרת", "שמלוין", "לו", "לאדם", "ומניחין", "לו", "ידיהן", "על", "ראשו", "ואומרים", "פלוני", "זה", "שפירש", "מן", "הצבור", "אל", "יראה", "בנחמת", "צבור"]

abbrev warning (distress withdraw excluded : Prop) := distress ∧ withdraw → excluded

theorem textualCase  :
    ((words.drop 2).take 7 = ["בזמן", "שישראל", "שרויין", "בצער", "ופירש", "אחד", "מהן"]) ∧
    (warning True False False ∧ ¬ warning True True False) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d w excluded : Prop) (say : warning d w excluded) (hd : d) (hw : w) :
    ((words.drop 22).take 9 = ["פלוני", "זה", "שפירש", "מן", "הצבור", "אל", "יראה", "בנחמת", "צבור"]) ∧
    (excluded) := by
  refine ⟨by decide, ?_⟩
  exact say ⟨hd, hw⟩

end Talmud.WithdrawalDuringCommunalDistress
