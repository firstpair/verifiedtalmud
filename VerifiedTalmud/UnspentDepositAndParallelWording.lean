import VerifiedTalmud.Catalog
/-! 43a:8. Under Rav Huna’s answer to Rav Naḥman, the treasurer’s liability in the permitted-use deposit attaches without spending. Compare a literal reading requiring expenditure. Repetition preserves parallel wording. In the unauthorized-use clause, spending by the money changer does not make the treasurer liable on either reading. -/
namespace Talmud.UnspentDepositAndParallelWording
open Catalog

def words : List String := ["אמר", "ליה", "הוא", "הדין", "אע\"ג", "דלא", "הוציא", "ואיידי", "דתנא", "רישא", "הוציא", "תנא", "סיפא", "נמי", "הוציא:"]

def context43ap6 : List String := ["איתיביה", "רב", "נחמן", "לרב", "הונא", "המפקיד", "מעות", "אצל", "שולחני", "אם", "צרורין", "לא", "ישתמש", "בהן", "לפיכך", "אם", "הוציא", "לא", "מעל", "הגזבר", "ואם", "מותרין", "ישתמש", "בהן", "לפיכך", "אם", "הוציא", "מעל", "הגזבר"]
def misuse (permission spent requiresSpending : Bool) :=
  permission && (spent || !requiresSpending)
def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((context43ap6.drop 1).take 2 = ["רב", "נחמן"]) else
  if p = «rav-huna» then decide ((context43ap6.drop 3).take 2 = ["לרב", "הונא"]) else
  false

theorem textualCase (permitted spent : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 2).take 5 = ["הוא", "הדין", "אע\"ג", "דלא", "הוציא"]) ∧
    (misuse permitted spent false ≠ misuse permitted spent true ↔ permitted = true ∧ spent = false) := by
  refine ⟨by decide, ?_⟩
  cases permitted <;> cases spent <;> decide

theorem consequence (spent need : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 7).take 8 = ["ואיידי", "דתנא", "רישא", "הוציא", "תנא", "סיפא", "נמי", "הוציא:"]) ∧
    (misuse false spent need = false) := by
  refine ⟨by decide, ?_⟩
  cases spent <;> cases need <;> decide

end Talmud.UnspentDepositAndParallelWording
