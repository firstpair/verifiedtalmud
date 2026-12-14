import VerifiedTalmud.Catalog
/-! 94b:6–7. The flag marks a first union that was betrothal only, where people may say it carried a condition. No condition can be supposed, so no bill of divorce is required. -/
namespace Talmud.BetrothalAssumedConditional
open Catalog

def paragraph6 : List String := ["ולאו", "איתמר", "עלה", "א\"ר", "גידל", "א\"ר", "חייא", "בר", "יוסף", "אמר", "רב", "האי", "אשת", "אח", "היכי", "דמי", "כגון", "שקדש", "אחיו", "את", "האשה", "והלך", "למדינת", "הים", "ושמע", "שמת", "אחיו", "ועמד", "ונשא", "את", "אשתו", "דאמרי", "אינשי", "הך", "קמא", "תנאה", "הוה", "ליה", "בקידושין", "והאי", "שפיר", "נסיב"]
def paragraph7 : List String := ["והאי", "אחות", "אשה", "נמי", "היכי", "דמי", "כגון", "שקידש", "את", "אשה", "והלכה", "למדינת", "הים", "ושמע", "שמתה", "עמד", "ונשא", "את", "אחותה", "דאמרי", "אינשי", "הך", "קמייתא", "תנאי", "הוה", "ליה", "בקדושיה", "והא", "שפיר", "נסיב", "אלא", "נשואין", "מי", "איכא", "למימר", "תנאה", "הוה", "ליה", "בנשואין"]

def words : List String := paragraph6 ++ paragraph7
abbrev rumourOfCondition (betrothalOnly : Bool) := betrothalOnly
abbrev needsGet (betrothalOnly : Bool) := rumourOfCondition betrothalOnly

def inPassage (p : Person) : Bool :=
  if p = «rav-giddel» then decide ((words.drop 4).take 1 = ["גידל"]) else
  if p = «rav-hiyya-b-yosef» then decide ((words.drop 6).take 3 = ["חייא", "בר", "יוסף"]) else
  if p = «rav» then decide ((words.drop 9).take 3 = ["אמר", "רב", "האי"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-giddel» = true ∧
     inPassage «rav-hiyya-b-yosef» = true ∧
     inPassage «rav» = true ∧
     (words.drop 16).take 8 = ["כגון", "שקדש", "אחיו", "את", "האשה", "והלך", "למדינת", "הים"]) ∧
    (needsGet b = true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence  :
    (inPassage «rav-giddel» = true ∧
     inPassage «rav-hiyya-b-yosef» = true ∧
     inPassage «rav» = true ∧
     (words.drop 69).take 3 = ["והא", "שפיר", "נסיב"]) ∧
    (needsGet false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BetrothalAssumedConditional
