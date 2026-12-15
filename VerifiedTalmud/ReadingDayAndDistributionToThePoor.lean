import VerifiedTalmud.Catalog
/-! 4b:21–24. Treat each reported reason as sufficient for this comparison. The carrying concern is shared with shofar and lulav. Use increasing day indices. Collection and distribution follow the actual reading day. -/
namespace Talmud.ReadingDayAndDistributionToThePoor
open Catalog

def paragraph21 : List String := ["דכולי", "עלמא", "מיהא", "מגילה", "בשבת", "לא", "קרינן", "מאי", "טעמא", "אמר", "רבה", "הכל", "חייבין", "בקריאת", "מגילה", "(ובתקיעת", "שופר)", "ואין", "הכל", "בקיאין", "במקרא", "מגילה", "גזירה", "שמא", "יטלנה", "בידו", "וילך", "אצל", "בקי", "ללמוד", "ויעבירנה", "ארבע", "אמות", "ברשות", "הרבים"]
def paragraph22 : List String := ["והיינו", "טעמא", "דשופר", "והיינו", "טעמא", "דלולב"]
def paragraph23 : List String := ["רב", "יוסף", "אמר", "מפני", "שעיניהן", "של", "עניים", "נשואות", "במקרא", "מגילה", "תניא", "נמי", "הכי", "אע\"פ", "שאמרו", "כפרים", "מקדימין", "ליום", "הכניסה", "גובין", "בו", "ביום", "ומחלקין", "בו", "ביום"]
def paragraph24 : List String := ["אע\"פ", "שאמרו", "אדרבה", "משום", "דאמרו", "הוא", "אלא", "הואיל", "ואמרו", "שכפרים", "מקדימין", "ליום", "הכניסה", "גובין", "בו", "ביום", "ומחלקין", "בו", "ביום", "מפני", "שעיניהם", "של", "עניים", "נשואות", "במקרא", "מגילה", "אבל"]

def words : List String := paragraph21 ++ paragraph22 ++ paragraph23 ++ paragraph24
abbrev gifts (reading : Nat) := (reading,reading)
abbrev reasons (carrying distribution : Bool) := carrying || distribution

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 10).take 1 = ["רבה"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 41).take 2 = ["רב", "יוסף"]) else
  false

theorem textualCase (c d : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 9).take 2 = ["אמר", "רבה"] ∧
     (words.drop 26).take 9 = ["וילך", "אצל", "בקי", "ללמוד", "ויעבירנה", "ארבע", "אמות", "ברשות", "הרבים"] ∧
     (words.drop 35).take 6 = ["והיינו", "טעמא", "דשופר", "והיינו", "טעמא", "דלולב"] ∧
     (words.drop 41).take 10 = ["רב", "יוסף", "אמר", "מפני", "שעיניהן", "של", "עניים", "נשואות", "במקרא", "מגילה"]) ∧
    (reasons c d ≠ c ↔ c = false ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases d <;> decide

theorem consequence (early usual : Nat) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 73).take 12 = ["הואיל", "ואמרו", "שכפרים", "מקדימין", "ליום", "הכניסה", "גובין", "בו", "ביום", "ומחלקין", "בו", "ביום"]) ∧
    (early < usual → (gifts early).1 < usual ∧ (gifts early).2 < usual) := by
  refine ⟨by decide, ?_⟩
  intro h; exact ⟨h,h⟩

end Talmud.ReadingDayAndDistributionToThePoor
