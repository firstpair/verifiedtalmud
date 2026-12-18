import VerifiedTalmud.Catalog
/-! 17b:1–4. Rava explains Trampling by a primary category and a subcategory. Eating has no listed subcategory in the objection. A different contrast is needed to explain both repetitions. Compare the domestic-only reading with the inclusive one. The derived wild-animal case is exactly where they differ, and the closing answer says the teacher put that case first. -/
namespace Talmud.TwoExplanationsForTheRepeatedAnimal
open Catalog

def paragraph1 : List String := ["גמ׳", "א\"ל", "רבינא", "לרבא", "היינו", "רגל", "היינו", "בהמה", "א\"ל", "תנא", "אבות", "וקתני", "תולדות"]
def paragraph2 : List String := ["אלא", "מעתה", "סיפא", "דקתני", "השן", "מועדת", "הבהמה", "מועדת", "מאי", "אבות", "ומאי", "תולדות", "איכא", "הוה", "קמהדר", "ליה", "בבדיחותא", "וא\"ל", "אנא", "שנאי", "חדא", "ואת", "שני", "חדא"]
def paragraph3 : List String := ["וטעמא", "מאי", "אמר", "רב", "אשי", "תנא", "שן", "דחיה", "וקתני", "שן", "דבהמה", "ס\"ד", "אמינא", "(שמות", "כב,", "ד)", "ושלח", "את", "בעירה", "כתיב", "בהמה", "אין", "חיה", "לא", "קמ\"ל", "דחיה", "בכלל", "בהמה"]
def paragraph4 : List String := ["אי", "הכי", "הא", "מבעי", "ליה", "למיתני", "ברישא", "האי", "דאתיא", "ליה", "מדרשא", "חביבא", "ליה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev covered1416 (subtype species : Bool) := subtype || species
abbrev eating1416 (includesWild wild : Bool) := !wild || includesWild

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 2).take 1 = ["רבינא"]) else
  if p = «rava» then decide ((words.drop 3).take 1 = ["לרבא"]) else
  if p = «rav-ashi» then decide ((words.drop 40).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 4).take 4 = ["היינו", "רגל", "היינו", "בהמה"] ∧
     (words.drop 9).take 4 = ["תנא", "אבות", "וקתני", "תולדות"] ∧
     (words.drop 21).take 5 = ["מאי", "אבות", "ומאי", "תולדות", "איכא"]) ∧
    (covered1416 true false = true ∧ covered1416 false false = false ∧ covered1416 false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 39).take 9 = ["אמר", "רב", "אשי", "תנא", "שן", "דחיה", "וקתני", "שן", "דבהמה"] ∧
     (words.drop 61).take 4 = ["קמ\"ל", "דחיה", "בכלל", "בהמה"] ∧
     (words.drop 72).take 6 = ["האי", "דאתיא", "ליה", "מדרשא", "חביבא", "ליה"]) ∧
    (eating1416 true w ≠ eating1416 false w ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.TwoExplanationsForTheRepeatedAnimal
