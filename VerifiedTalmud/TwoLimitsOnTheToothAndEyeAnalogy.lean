import VerifiedTalmud.Catalog
/-! 24b:2–5. Take the jaw injury as visible and permanent. The aligned discussion says it does not prevent normal function. The closing challenge preserves permanence as a constraint on the amplification. Assume the other conditions of emancipation. -/
namespace Talmud.TwoLimitsOnTheToothAndEyeAnalogy
open Catalog

def paragraph2 : List String := ["ואימא", "(שמות", "כא,", "כ)", "כי", "יכה", "כלל", "שן", "ועין", "פרט", "כלל", "ופרט", "אין", "בכלל", "אלא", "מה", "שבפרט", "שן", "ועין", "אין", "מידי", "אחרינא", "לא"]
def paragraph3 : List String := ["(שמות", "כא,", "כו)", "לחפשי", "ישלחנו", "חזר", "וכלל", "כלל", "ופרט", "וכלל", "אי", "אתה", "דן", "אלא", "כעין", "הפרט", "מה", "הפרט", "מפורש", "מום", "שבגלוי", "ואינן", "חוזרים", "אף", "כל", "מומין", "שבגלוי", "ואינן", "חוזרין"]
def paragraph4 : List String := ["אי", "מה", "הפרט", "מפורש", "מומין", "שבגלוי", "ובטל", "ממלאכתו", "ואינו", "חוזר", "אף", "כל", "מומין", "שבגלוי", "ואינו", "חוזר", "ובטל", "ממלאכתו", "אלמה", "תניא", "תלש", "בזקנו", "ודילדל", "בו", "עצם", "עבד", "יוצא", "בהם", "לחירות", "לחפשי", "ישלחנו", "ריבויא", "הוא"]
def paragraph5 : List String := ["ואי", "ריבויא", "הוא", "אפי'", "הכהו", "על", "ידו", "וצמתה", "וסופה", "לחזור", "נמי", "אלמה", "תניא", "הכהו", "על", "ידו", "וצמתה", "וסופה", "לחזור", "אין", "עבד", "יוצא", "בה", "לחירות", "א\"כ", "שן", "ועין", "מאי", "אהני", "ליה"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
abbrev qualifies (visible permanent : Bool) := visible && permanent
abbrev narrower (visible permanent disabled : Bool) := qualifies visible permanent && disabled

theorem textualCase (d : Bool) :
    ((words.drop 42).take 4 = ["מום", "שבגלוי", "ואינן", "חוזרים"] ∧
     (words.drop 72).take 9 = ["תלש", "בזקנו", "ודילדל", "בו", "עצם", "עבד", "יוצא", "בהם", "לחירות"]) ∧
    (qualifies true true ≠ narrower true true d ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (v : Bool) :
    ((words.drop 102).take 7 = ["וסופה", "לחזור", "אין", "עבד", "יוצא", "בה", "לחירות"] ∧
     (words.drop 109).take 6 = ["א\"כ", "שן", "ועין", "מאי", "אהני", "ליה"]) ∧
    (qualifies v false = false ∧ qualifies v true = v) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.TwoLimitsOnTheToothAndEyeAnalogy
