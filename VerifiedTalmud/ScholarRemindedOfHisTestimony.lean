import VerifiedTalmud.Catalog
/-! 20b:1. The flags mark that the witness is a Torah scholar and that the reminder comes from the litigant himself. Only a litigant reminding an ordinary witness is excluded. The flags mark that Rav Ashi was reminded by the litigant and that he is a scholar. With both he may testify. Rav Kahana is left unnamed under the project rule. -/
namespace Talmud.ScholarRemindedOfHisTestimony
open Catalog

def words : List String := ["ואי", "צורבא", "מרבנן", "הוא", "אפילו", "עצמו", "כי", "הא", "דרב", "אשי", "הוה", "ידיע", "ליה", "בסהדותא", "לרב", "כהנא", "אמר", "ליה", "מי", "דכיר", "מר", "האי", "סהדותא", "אמר", "ליה", "לא", "ולאו", "הכי", "והכי", "הוה", "א\"ל", "לא", "ידענא", "לסוף", "אידכר", "רב", "אשי", "אסהיד", "ליה", "חזייה", "לרב", "כהנא", "דהוה", "מחסם", "א\"ל", "מי", "סברת", "עלך", "קא", "סמיכנא", "אנא", "הוא", "דרמאי", "אנפשאי", "ואדכרי"]

abbrev mayBeReminded (scholar byLitigant : Bool) : Bool := scholar || !byLitigant
abbrev testifiesAfterReminder (reminded scholar : Bool) : Bool := reminded && scholar

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 8).take 2 = ["דרב", "אשי"]) else
  false

theorem textualCase (s l : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 4).take 2 = ["אפילו", "עצמו"]) ∧
    (mayBeReminded s l = false ↔ s = false ∧ l = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases l <;> decide

theorem consequence (r s : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 18).take 5 = ["מי", "דכיר", "מר", "האי", "סהדותא"]) ∧
    (testifiesAfterReminder r s = true ↔ r = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases s <;> decide

end Talmud.ScholarRemindedOfHisTestimony
