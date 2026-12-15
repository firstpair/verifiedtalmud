import VerifiedTalmud.Catalog
/-! 2a:5–6. First flag: the field needs irrigation; second: the spring is new. One might think an established spring permits watering even a rain-fed field. First flag: the field needs irrigation; second: it is a rain-fed field. Whatever the spring, only the field that needs irrigation may be watered on the intermediate days. -/
namespace Talmud.IrrigatedFieldAndRainFedField
open Catalog

def paragraph5 : List String := ["אמרי", "אצטריך", "אי", "תנא", "מעיין", "שיצא", "בתחילה", "הוה", "אמינא", "הכא", "הוא", "דבית", "השלחין", "אין", "בית", "הבעל", "לא", "משום", "דאתי", "לאינפולי", "אבל", "מעיין", "שלא", "יצא", "בתחילה", "דלא", "אתי", "לאינפולי", "אימא", "אפילו", "בית", "הבעל", "נמי"]
def paragraph6 : List String := ["קא", "משמע", "לן", "לא", "שנא", "מעיין", "שיצא", "בתחילה", "ולא", "שנא", "מעיין", "שלא", "יצא", "בתחילה", "בית", "השלחין", "אין", "בית", "הבעל", "לא"]

def words : List String := paragraph5 ++ paragraph6
abbrev mistakenReading (thirstyField newSpring : Bool) : Bool := thirstyField || !newSpring
abbrev mayWater (thirstyField rainFed : Bool) : Bool := thirstyField && !rainFed

theorem textualCase (n : Bool) :
    ((words.drop 2).take 5 = ["אי", "תנא", "מעיין", "שיצא", "בתחילה"]) ∧
    (mistakenReading false false = true ∧ mistakenReading false true = false ∧ mistakenReading true n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (f : Bool) :
    ((words.drop 47).take 6 = ["בית", "השלחין", "אין", "בית", "הבעל", "לא"]) ∧
    (mayWater true false = true ∧ mayWater f true = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.IrrigatedFieldAndRainFedField
