import VerifiedTalmud.Catalog
/-! 48b:14–15. Restrict the comparison to preparation status and fix the target as defective. The item that left is disqualified here and valid at a private altar. The cited inference crosses the proposed boundary. Leave the answer open. -/
namespace Talmud.PreparationStatusAndTheOutsidePrecedent
open Catalog

def paragraph14 : List String := ["אמר", "רב", "שימי", "בר", "אשי", "דנין", "דבר", "שלא", "בהכשירו", "מדבר", "שלא", "בהכשירו", "ואין", "דנין", "דבר", "שלא", "בהכשירו", "מדבר", "שבהכשירו"]
def paragraph15 : List String := ["ולא", "והא", "תניא", "מנין", "ליוצא", "שאם", "עלה", "לא", "ירד", "שהרי", "יוצא", "כשר", "בבמה"]

def words : List String := paragraph14 ++ paragraph15
abbrev comparable (targetValid sourceValid : Bool) := decide (targetValid = sourceValid)

def inPassage (p : Person) : Bool :=
  if p = «rav-shimi-b-ashi» then decide ((words.drop 1).take 4 = ["רב", "שימי", "בר", "אשי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-shimi-b-ashi» = true ∧
     (words.drop 0).take 12 = ["אמר", "רב", "שימי", "בר", "אשי", "דנין", "דבר", "שלא", "בהכשירו", "מדבר", "שלא", "בהכשירו"] ∧
     (words.drop 12).take 7 = ["ואין", "דנין", "דבר", "שלא", "בהכשירו", "מדבר", "שבהכשירו"]) ∧
    (comparable false s = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rav-shimi-b-ashi» = true ∧
     (words.drop 22).take 10 = ["מנין", "ליוצא", "שאם", "עלה", "לא", "ירד", "שהרי", "יוצא", "כשר", "בבמה"]) ∧
    (comparable false true = false ∧ comparable false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PreparationStatusAndTheOutsidePrecedent
