import VerifiedTalmud.Catalog
/-! 106b:5–7. Model only Rabbi Yitzhak’s two examples of conflict between conduct and teaching. Knowledge alone does not settle either one. Represent the gloss as outward recitation without inward acceptance. The model describes the interpretation. -/
namespace Talmud.DoegAndTheTwoPsalmReadings
open Catalog

def paragraph5 : List String := ["(סימן", "גבור", "ורשע", "וצדיק", "חיל", "וסופר)"]
def paragraph6 : List String := ["א\"ר", "יצחק", "מאי", "דכתיב", "(תהלים", "נב,", "ג)", "מה", "תתהלל", "ברעה", "הגבור", "חסד", "אל", "כל", "היום", "אמר", "לו", "הקב\"ה", "לדואג", "לא", "גבור", "בתורה", "אתה", "מה", "תתהלל", "ברעה", "לא", "חסד", "אל", "נטוי", "עליך", "כל", "היום"]
def paragraph7 : List String := ["וא\"ר", "יצחק", "מאי", "דכתיב", "(תהלים", "נ,", "טז)", "ולרשע", "אמר", "אלהים", "מה", "לך", "לספר", "חוקי", "אמר", "לו", "הקב\"ה", "לדואג", "הרשע", "מה", "לך", "לספר", "חוקי", "כשאתה", "מגיע", "לפרשת", "מרצחים", "ופרשת", "מספרי", "לשון", "הרע", "מה", "אתה", "דורש", "בהם", "(תהלים", "נ,", "טז)", "ותשא", "בריתי", "עלי", "פיך", "אמר", "ר'", "אמי", "אין", "תורתו", "של", "דואג", "אלא", "משפה", "ולחוץ"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev consistentTeaching (murder slander : Bool) := !murder && !slander
abbrev lipService (recites internalizes : Bool) := recites && !internalizes

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 6).take 2 = ["א\"ר", "יצחק"]) else
  if p = «doeg» then decide ((words.drop 24).take 1 = ["לדואג"]) else
  if p = «rabbi-ammi» then decide ((words.drop 82).take 2 = ["ר'", "אמי"]) else
  false

theorem textualCase (m s : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     inPassage «doeg» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 25).take 4 = ["לא", "גבור", "בתורה", "אתה"] ∧
     (words.drop 62).take 12 = ["כשאתה", "מגיע", "לפרשת", "מרצחים", "ופרשת", "מספרי", "לשון", "הרע", "מה", "אתה", "דורש", "בהם"]) ∧
    (consistentTeaching m s = false ↔ m = true ∨ s = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases s <;> decide

theorem consequence (i : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     inPassage «doeg» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 77).take 4 = ["ותשא", "בריתי", "עלי", "פיך"] ∧
     (words.drop 81).take 10 = ["אמר", "ר'", "אמי", "אין", "תורתו", "של", "דואג", "אלא", "משפה", "ולחוץ"]) ∧
    (lipService true i = true ↔ i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.DoegAndTheTwoPsalmReadings
