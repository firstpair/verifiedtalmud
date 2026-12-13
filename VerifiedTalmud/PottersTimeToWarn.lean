import VerifiedTalmud.Catalog
/-! 31a:5–7. Assume an accidental fall, a failure to rise and no warning. Rav Naḥman bar Yitzḥak extends liability even to the case without time to rise. Compare failures after the fall, taking an effective warning as sufficient. Rabbi Yoḥanan excuses silence when the fallen potter is preoccupied. -/
namespace Talmud.PottersTimeToWarn
open Catalog

def paragraph5 : List String := ["גמ׳", "אמר", "רבי", "יוחנן", "לא", "תימא", "מתני'", "ר'", "מאיר", "היא", "דאמר", "נתקל", "פושע", "הוא", "וחייב", "אלא", "אפילו", "לרבנן", "דאמרי", "אנוס", "הוא", "ופטור", "הכא", "חייב", "שהיה", "לו", "לעמוד", "ולא", "עמד"]
def paragraph6 : List String := ["רב", "נחמן", "בר", "יצחק", "אמר", "אפילו", "תימא", "לא", "היה", "לו", "לעמוד", "היה", "לו", "להזהיר", "ולא", "הזהיר"]
def paragraph7 : List String := ["ורבי", "יוחנן", "אמר", "כיון", "דלא", "היה", "לו", "לעמוד", "לא", "היה", "לו", "להזהיר", "דטריד"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
def omission (sage : Person) (couldRise warned : Bool) := !warned && (couldRise || decide (sage = «rav-nahman-b-yitzhak»))

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 2 = ["רבי", "יוחנן"]) else
  if p = «rabbi-meir» then decide ((words.drop 8).take 1 = ["מאיר"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 29).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  false

theorem textualCase (couldRise : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 16).take 2 = ["אפילו", "לרבנן"] ∧
     (words.drop 24).take 5 = ["שהיה", "לו", "לעמוד", "ולא", "עמד"] ∧
     (words.drop 40).take 5 = ["היה", "לו", "להזהיר", "ולא", "הזהיר"]) ∧
    ((omission «rabbi-yochanan-b-napacha» couldRise false = true ∧ omission «rav-nahman-b-yitzhak» couldRise false = true) ↔ couldRise = true) := by
  refine ⟨by decide, ?_⟩
  cases couldRise <;> decide

theorem consequence (couldRise warned : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 53).take 5 = ["לא", "היה", "לו", "להזהיר", "דטריד"] ∧
     (words.drop 40).take 5 = ["היה", "לו", "להזהיר", "ולא", "הזהיר"]) ∧
    (omission «rabbi-yochanan-b-napacha» couldRise warned ≠ omission «rav-nahman-b-yitzhak» couldRise warned ↔ couldRise = false ∧ warned = false) := by
  refine ⟨by decide, ?_⟩
  cases couldRise <;> cases warned <;> decide

end Talmud.PottersTimeToWarn
