import VerifiedTalmud.Catalog
/-! 75a:4–6. On the initial reading use a two-part condition. Compare it with a rule checking only elapsed time, holding other conditions fixed. On the opposing reading, model two potential restrictions on inference, duration after birth and lack of an exception for the zav. Allow the two cases to vary independently. Requiring atonement in both needs both premises. -/
namespace Talmud.PurificationAndTwoSacredFoodVerses
open Catalog

def paragraph4 : List String := ["ואי", "כתב", "רחמנא", "עד", "מלאת", "הוה", "אמינא", "אפילו", "בלא", "טבילה", "כתב", "רחמנא", "עד", "אשר", "יטהר"]
def paragraph5 : List String := ["ולהך", "תנא", "דפליג", "עליה", "דתנא", "דבי", "ר'", "ישמעאל", "דאמר", "בזב", "בעל", "ג'", "ראיות", "ובמצורע", "מוחלט", "הכתוב", "מדבר", "והאי", "עד", "אשר", "יטהר", "עד", "דמייתי", "כפרה", "תרי", "קראי", "בקדשים", "ל\"ל"]
def paragraph6 : List String := ["צריכי", "דאי", "כתב", "רחמנא", "ביולדת", "משום", "דמרובה", "טומאתה", "אבל", "בזב", "אימא", "לא", "ואי", "כתב", "רחמנא", "בזב", "דלא", "הותר", "מכללו", "אבל", "יולדת", "אימא", "לא", "צריכא"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
def ready (term immersion : Bool) := term && immersion
def model (birthText dischargeText afterBirth : Bool) :=
  if afterBirth then birthText else dischargeText

theorem textualCase (complete immersed : Bool) :
    ((words.drop 3).take 2 = ["עד", "מלאת"] ∧
     (words.drop 7).take 3 = ["אפילו", "בלא", "טבילה"] ∧
     (words.drop 12).take 3 = ["עד", "אשר", "יטהר"]) ∧
    (ready complete immersed ≠ complete ↔ complete = true ∧ immersed = false) := by
  refine ⟨by decide, ?_⟩
  cases complete <;> cases immersed <;> decide

theorem consequence (b z : Bool) :
    ((words.drop 17).take 6 = ["דפליג", "עליה", "דתנא", "דבי", "ר'", "ישמעאל"] ∧
     (words.drop 36).take 3 = ["עד", "דמייתי", "כפרה"] ∧
     (words.drop 39).take 4 = ["תרי", "קראי", "בקדשים", "ל\"ל"] ∧
     (words.drop 47).take 4 = ["ביולדת", "משום", "דמרובה", "טומאתה"] ∧
     (words.drop 58).take 4 = ["בזב", "דלא", "הותר", "מכללו"]) ∧
    ((model b z true = true ∧ model b z false = true) ↔ b = true ∧ z = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases z <;> decide

end Talmud.PurificationAndTwoSacredFoodVerses
