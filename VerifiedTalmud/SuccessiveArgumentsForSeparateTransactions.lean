import VerifiedTalmud.Catalog
/-! 6b:10–12. Number trade, borrowing goods, borrowing money and collecting payment in order from zero. A proposed cutoff at trade omits goods. Including the prestige of lending goods still leaves monetary loans unsettled. The argument about expected recovery can cover the first three transactions without covering collection. This tests the proposed inference. -/
namespace Talmud.SuccessiveArgumentsForSeparateTransactions
open Catalog

def paragraph10 : List String := ["וצריכי", "דאי", "תנא", "לשאת", "ולתת", "עמהן", "משום", "דקא", "מרווח", "להו", "ואזיל", "ומודה", "אבל", "לשאול", "מהן", "דמעוטי", "קא", "ממעט", "להו", "שפיר", "דמי"]
def paragraph11 : List String := ["ואי", "תנא", "לשאול", "מהן", "משום", "דחשיבא", "ליה", "מילתא", "ואזיל", "ומודה", "אבל", "ללוות", "מהן", "צערא", "בעלמא", "אית", "ליה", "אמר", "תוב", "לא", "הדרי", "זוזי"]
def paragraph12 : List String := ["ואי", "תנא", "ללוות", "מהן", "משום", "דקאמר", "בעל", "כרחיה", "מיפרענא", "והשתא", "מיהא", "אזיל", "ומודה", "אבל", "ליפרע", "מהן", "דתו", "לא", "הדרי", "זוזי", "אימא", "צערא", "אית", "ליה", "ולא", "אזיל", "ומודה", "צריכא"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev explained151 (limitCase transaction : Nat) := transaction ≤ limitCase

theorem textualCase  :
    ((words.drop 1).take 5 = ["דאי", "תנא", "לשאת", "ולתת", "עמהן"] ∧
     (words.drop 12).take 3 = ["אבל", "לשאול", "מהן"] ∧
     (words.drop 21).take 4 = ["ואי", "תנא", "לשאול", "מהן"] ∧
     (words.drop 31).take 3 = ["אבל", "ללוות", "מהן"]) ∧
    (explained151 0 0 ∧ ¬ explained151 0 1 ∧ explained151 1 1 ∧ ¬ explained151 1 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 43).take 4 = ["ואי", "תנא", "ללוות", "מהן"] ∧
     (words.drop 56).take 3 = ["אבל", "ליפרע", "מהן"] ∧
     (words.drop 70).take 1 = ["צריכא"]) ∧
    ((∀ t, t < 3 → explained151 2 t) ∧ ¬ explained151 2 3) := by
  refine ⟨by decide, ?_⟩
  exact ⟨fun t ht => by unfold explained151; omega, by decide⟩

end Talmud.SuccessiveArgumentsForSeparateTransactions
