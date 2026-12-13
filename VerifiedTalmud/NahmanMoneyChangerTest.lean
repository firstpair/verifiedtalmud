import VerifiedTalmud.Catalog
/-! 43a:6–7. Contrast the expenditure condition in Rav Naḥman’s objection with a proposed test based on permission to use alone. Neither is asserted as a final ruling. Agreement for both kinds of deposit holds exactly when expenditure is given. -/
namespace Talmud.NahmanMoneyChangerTest
open Catalog

def paragraph6 : List String := ["איתיביה", "רב", "נחמן", "לרב", "הונא", "המפקיד", "מעות", "אצל", "שולחני", "אם", "צרורין", "לא", "ישתמש", "בהן", "לפיכך", "אם", "הוציא", "לא", "מעל", "הגזבר", "ואם", "מותרין", "ישתמש", "בהן", "לפיכך", "אם", "הוציא", "מעל", "הגזבר"]
def paragraph7 : List String := ["ואי", "אמרת", "אפילו", "נאנסו", "מאי", "איריא", "הוציא", "אפילו", "לא", "הוציא", "נמי"]

def words : List String := paragraph6 ++ paragraph7
abbrev cited (loose spent : Bool) := loose = true ∧ spent = true

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 2).take 1 = ["נחמן"]) else
  if p = «rav-huna» then decide ((words.drop 4).take 1 = ["הונא"]) else
  false

theorem textualCase (loose spent : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 9).take 5 = ["אם", "צרורין", "לא", "ישתמש", "בהן"] ∧
     (words.drop 20).take 4 = ["ואם", "מותרין", "ישתמש", "בהן"] ∧
     (words.drop 25).take 4 = ["אם", "הוציא", "מעל", "הגזבר"]) ∧
    ((loose = true ∧ ¬ cited loose spent) ↔ loose = true ∧ spent = false) := by
  refine ⟨by decide, ?_⟩
  cases loose <;> cases spent <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 29).take 4 = ["ואי", "אמרת", "אפילו", "נאנסו"] ∧
     (words.drop 36).take 4 = ["אפילו", "לא", "הוציא", "נמי"]) ∧
    ((∀ l : Bool, cited l s ↔ l = true) ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.NahmanMoneyChangerTest
