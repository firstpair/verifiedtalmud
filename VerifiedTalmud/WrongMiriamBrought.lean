import VerifiedTalmud.Catalog
/-! 4b:11–12. Code each woman by whether she is the hairdresser. The story is told of the angel of death in the presence of Rav Beivai bar Abaye, and Rav Yosef cites it. A true flag means she has already been brought. -/
namespace Talmud.WrongMiriamBrought
open Catalog

def paragraph11 : List String := ["רב", "יוסף", "כי", "מטי", "להאי", "קרא", "בכי", "(משלי", "יג,", "כג)", "ויש", "נספה", "בלא", "משפט", "אמר", "מי", "איכא", "דאזיל", "בלא", "זמניה", "אין", "כי", "הא", "דרב", "ביבי", "בר", "אביי", "הוה", "שכיח", "גביה", "מלאך", "המות", "אמר", "ליה", "לשלוחיה", "זיל", "אייתי", "לי", "מרים", "מגדלא", "שיער", "נשייא", "אזל", "אייתי", "ליה", "מרים", "מגדלא", "דרדקי"]
def paragraph12 : List String := ["אמר", "ליה", "אנא", "מרים", "מגדלא", "שיער", "נשייא", "אמרי", "לך", "אמר", "ליה", "אי", "הכי", "אהדרה", "אמר", "ליה", "הואיל", "ואייתיתה", "ליהוי", "למניינא", "אלא", "היכי", "יכלת", "לה", "הות", "נקיטא", "מתארא", "בידה", "והות", "קא", "שגרא"]

def words : List String := paragraph11 ++ paragraph12
abbrev mistaken (sought brought : Bool) := sought != brought
abbrev sentBack (alreadyBrought : Bool) := !alreadyBrought

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 1).take 1 = ["יוסף"]) else
  if p = «rav-bivi-b-abaye» then decide ((words.drop 24).take 3 = ["ביבי", "בר", "אביי"]) else
  false

theorem textualCase (s b : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-bivi-b-abaye» = true ∧
     (words.drop 35).take 7 = ["זיל", "אייתי", "לי", "מרים", "מגדלא", "שיער", "נשייא"]) ∧
    (mistaken s b = true ↔ s ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-bivi-b-abaye» = true ∧
     (words.drop 64).take 4 = ["הואיל", "ואייתיתה", "ליהוי", "למניינא"]) ∧
    (sentBack b = true ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.WrongMiriamBrought
