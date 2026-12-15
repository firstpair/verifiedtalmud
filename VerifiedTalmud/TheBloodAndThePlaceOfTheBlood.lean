import VerifiedTalmud.Catalog
/-! 10a:3–5. Use the two possible restrictive readings as the starting point. The location remains after the blood is wiped away. Compare the two phrases cited by Rava with the location phrase alone. Leave his further question about the right side separate. -/
namespace Talmud.TheBloodAndThePlaceOfTheBlood
open Catalog

def paragraph3 : List String := ["הני", "צריכי", "אי", "כתב", "רחמנא", "על", "דם", "האשם", "הוה", "אמינא", "איתיה", "אין", "נתקנח", "לא", "כתב", "רחמנא", "על", "מקום"]
def paragraph4 : List String := ["ואי", "כתב", "רחמנא", "על", "מקום", "הוה", "אמינא", "דוקא", "נתקנח", "אבל", "איתיה", "אימא", "הוי", "חציצה", "קמ\"ל", "על", "דם", "האשם:"]
def paragraph5 : List String := ["אמר", "רבא", "מאחר", "דכתיב", "על", "דם", "האשם", "ועל", "מקום", "[דם]", "האשם", "וכתיבא", "ימנית", "בדם", "על", "בהן", "ידו", "הימנית", "ועל", "בהן", "רגלו", "הימנית", "וכתיבי", "בשמן", "דמצורע", "עשיר", "ועני", "למה", "לי"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev supported (present bloodPhrase placePhrase : Bool) := (present && bloodPhrase) || (!present && placePhrase)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 37).take 1 = ["רבא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 10).take 4 = ["איתיה", "אין", "נתקנח", "לא"] ∧
     (words.drop 14).take 4 = ["כתב", "רחמנא", "על", "מקום"]) ∧
    (supported p true true ≠ supported p true false ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 25).take 7 = ["דוקא", "נתקנח", "אבל", "איתיה", "אימא", "הוי", "חציצה"] ∧
     (words.drop 36).take 11 = ["אמר", "רבא", "מאחר", "דכתיב", "על", "דם", "האשם", "ועל", "מקום", "[דם]", "האשם"]) ∧
    (supported p true true ≠ supported p false true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TheBloodAndThePlaceOfTheBlood
