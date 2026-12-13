import VerifiedTalmud.Catalog
/-! 22b:5–6. The objection points to possible loss of wages. The reply illustrated by Rabbah’s proverb adds mutual familiarity. In this two-condition account the added premise matters exactly when the wage is at stake. Even holding the financial risk fixed, the two cases can differ exactly when the risk is present and knowledge differs. The claim models the proposed explanation in this passage. -/
namespace Talmud.RabbahAndTheShepherdsWages
open Catalog

def paragraph5 : List String := ["אלא", "הא", "דתניא", "אין", "מוסרין", "בהמה", "לרועה", "שלהן", "לימא", "רועה", "שלהן", "מתיירא", "משום", "הפסד", "שכרו"]
def paragraph6 : List String := ["אינהו", "דידעי", "בהדדי", "מרתתי", "אנן", "דלא", "ידעינן", "בהו", "לא", "מרתתי", "אמר", "רבה", "היינו", "דאמרי", "אינשי", "מכתבא", "גללא", "בזע", "רגלא", "בחבריה", "ידע"]

def words : List String := paragraph5 ++ paragraph6
def deters (loss known : Bool) := loss && known

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 26).take 1 = ["רבה"]) else
  false

theorem textualCase (l k : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 8).take 7 = ["לימא", "רועה", "שלהן", "מתיירא", "משום", "הפסד", "שכרו"] ∧
     (words.drop 15).take 4 = ["אינהו", "דידעי", "בהדדי", "מרתתי"]) ∧
    (deters l k ≠ l ↔ l = true ∧ k = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases k <;> decide

theorem consequence (l a b : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 19).take 6 = ["אנן", "דלא", "ידעינן", "בהו", "לא", "מרתתי"] ∧
     (words.drop 33).take 3 = ["רגלא", "בחבריה", "ידע"]) ∧
    (deters l a ≠ deters l b ↔ l = true ∧ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases a <;> cases b <;> decide

end Talmud.RabbahAndTheShepherdsWages
