import VerifiedTalmud.Catalog
/-! 34b:4–6. One answer denies the effect. For an unintended effect the later distinction also removes the objection when the prohibition is rabbinic. Compare only these two responses. Holding the effect and intention fixed, changing the category of the prohibition matters exactly when the effect occurs unintentionally. -/
namespace Talmud.AbayeAndTwoGroundsForTheException
open Catalog

def paragraph4 : List String := ["אם", "היה", "כ\"ג", "זקן", "או", "איסטניס", "וכו'", "תניא", "א\"ר", "יהודה", "עששיות", "של", "ברזל", "היו", "מחמין", "מערב", "יוה\"כ", "ומטילין", "לתוך", "צונן", "כדי", "שתפיג", "צינתן", "והלא", "מצרף", "אמר", "רב", "ביבי", "שלא", "הגיע", "לצירוף", "אביי", "אמר", "אפי'", "תימא", "שהגיע", "לצירוף", "דבר", "שאין", "מתכוין", "מותר"]
def paragraph5 : List String := ["ומי", "אמר", "אביי", "הכי", "והתניא", "(ויקרא", "יב,", "ג)", "בשר", "ערלתו", "אפי'", "במקום", "שיש", "שם", "בהרת", "יקוץ", "דברי", "ר'", "יאשיה", "והוינן", "בה", "קרא", "ל\"ל", "ואמר", "אביי", "לר'", "יהודה", "דאמר", "דבר", "שאין", "מתכוין", "אסור"]
def paragraph6 : List String := ["הני", "מילי", "בכל", "התורה", "כולה", "אבל", "הכא", "צירוף", "דרבנן", "הוא"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
def objection (effect intentional rabbinic : Bool) := effect && (intentional || !rabbinic)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 31).take 1 = ["אביי"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 9).take 1 = ["יהודה"]) else
  false

theorem textualCase (e i r : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 28).take 3 = ["שלא", "הגיע", "לצירוף"] ∧
     (words.drop 35).take 6 = ["שהגיע", "לצירוף", "דבר", "שאין", "מתכוין", "מותר"] ∧
     (words.drop 78).take 5 = ["אבל", "הכא", "צירוף", "דרבנן", "הוא"]) ∧
    (objection e i r ≠ e ↔ e = true ∧ i = false ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases i <;> cases r <;> decide

theorem consequence (e i : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 69).take 4 = ["דבר", "שאין", "מתכוין", "אסור"] ∧
     (words.drop 73).take 5 = ["הני", "מילי", "בכל", "התורה", "כולה"] ∧
     (words.drop 78).take 5 = ["אבל", "הכא", "צירוף", "דרבנן", "הוא"]) ∧
    (objection e i true ≠ objection e i false ↔ e = true ∧ i = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases i <;> decide

end Talmud.AbayeAndTwoGroundsForTheException
