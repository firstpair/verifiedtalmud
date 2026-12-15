import VerifiedTalmud.Catalog
/-! 19a:4–5. The mishna Rav Ashi found says the fourth degree is unfit in sacred food and the third in teruma; so no tanna teaches a fourth degree in teruma. Rav Ashi, or some say Rav Kahana; Rav Kahana is left unnamed. Anyone the model marks as the finder under the first version is Rav Ashi. -/
namespace Talmud.FourthDegreeInSacredThirdInTeruma
open Catalog

def paragraph4 : List String := ["א\"ל", "דלא", "לישתמיט", "תנא", "וליתני", "רביעי", "בתרומה", "וחמישי", "בקודש", "ונימא", "ר\"ע", "היא", "ואנן", "אהכי", "ניקום", "ונסמוך"]
def paragraph5 : List String := ["נפק", "רב", "אשי", "ואי", "תימא", "רב", "כהנא", "דק", "ואשכח", "הא", "דתנן", "הכלי", "מצרף", "את", "מה", "שבתוכו", "לקודש", "אבל", "לא", "לתרומה", "והרביעי", "בקודש", "פסול", "והשלישי", "בתרומה"]

def words : List String := paragraph4 ++ paragraph5
abbrev unfit (sacred : Bool) (degree : Nat) : Bool := decide (degree ≤ (if sacred then 4 else 3))
abbrev found (p : Person) : Bool := decide (p = «rav-ashi»)

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 16).take 3 = ["נפק", "רב", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 36).take 5 = ["והרביעי", "בקודש", "פסול", "והשלישי", "בתרומה"]) ∧
    (unfit true 4 = true ∧ unfit false 3 = true ∧ unfit false 4 = false ∧ unfit true 5 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 16).take 5 = ["נפק", "רב", "אשי", "ואי", "תימא"]) ∧
    (∀ p : Person, found p = true → p = «rav-ashi») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

end Talmud.FourthDegreeInSacredThirdInTeruma
