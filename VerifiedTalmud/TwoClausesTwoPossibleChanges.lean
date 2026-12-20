import VerifiedTalmud.Catalog
/-! 66b:5. The argument contrasts the account of pinching attributed to Rabbi Elazar son of Rabbi Shimon with changing the sprinkling. Given the latter clause concerns sprinkling, the inference to the first requires uniform interpretation. Let true mark a change in sprinkling and false a change in pinching. Even a fixed reading of the latter leaves two possibilities for the former. -/
namespace Talmud.TwoClausesTwoPossibleChanges
open Catalog

def words : List String := ["מידי", "איריא", "הא", "כדאיתא", "והא", "כדאיתא:"]
def context66bp1 : List String := ["גמ׳", "דשני", "במאי", "אילימא", "דשני", "במליקה", "נימא", "דלא", "כר'", "אלעזר", "בר'", "שמעון", "דאמר", "שמעתי", "שמבדילין", "בחטאת", "העוף"]
def context66bp4 : List String := ["הכי", "נמי", "מסתברא", "מדקתני", "סיפא", "עשאה", "למעלה", "כמעשה", "כולן", "פסולה", "ואפילו", "כמעשה", "חטאת", "לשם", "חטאת", "דשני", "במאי", "אילימא", "דשני", "במליקה", "האמר", "מר", "מליקה", "בכל", "מקום", "במזבח", "כשירה", "אלא", "לאו", "דשני", "בהזאה", "ומדסיפא", "בהזאה", "רישא", "נמי", "בהזאה"]


def uniform (firstSprinkling lastSprinkling : Bool) := decide (firstSprinkling = lastSprinkling)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shimon» then decide ((context66bp1.drop 9).take 3 = ["אלעזר", "בר'", "שמעון"]) else
  false

theorem hiddenAssumption (first : Bool) :
    (inPassage «rabbi-elazar-b-shimon» = true ∧
     (context66bp4.drop 22).take 5 = ["מליקה", "בכל", "מקום", "במזבח", "כשירה"] ∧
     (context66bp4.drop 31).take 5 = ["ומדסיפא", "בהזאה", "רישא", "נמי", "בהזאה"] ∧
     (words.drop 0).take 2 = ["מידי", "איריא"]) ∧
    (uniform first true = true ↔ first = true) := by
  refine ⟨by decide, ?_⟩
  cases first <;> decide

theorem distinctReadings :
    ((context66bp4.drop 31).take 5 = ["ומדסיפא", "בהזאה", "רישא", "נמי", "בהזאה"] ∧
     (words.drop 2).take 4 = ["הא", "כדאיתא", "והא", "כדאיתא:"]) ∧
    (∃ a b : Bool, a ≠ b ∧ uniform a true = false ∧ uniform b true = true) := by
  refine ⟨by decide, ?_⟩
  exact ⟨false, true, by decide⟩

end Talmud.TwoClausesTwoPossibleChanges
