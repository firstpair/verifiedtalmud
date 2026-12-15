import VerifiedTalmud.Catalog
/-! 37b:15–17. First flag: she rested from the labor pains for a day; second: she rested from the bleeding. Resting from both clearly makes her a zava at birth; the mishna teaches that resting from the pains alone does too. Days are counted: two with pains and one at ease would already suffice for the case as taught. -/
namespace Talmud.RestFromPainsOnlyAndThreeDays
open Catalog

def paragraph15 : List String := ["אמר", "לך", "רב", "חסדא", "לא", "מבעיא", "מזה", "ומזה", "דטמאה", "דפסקי", "להו", "חיילות", "לגמרי", "אבל", "מן", "הצער", "ולא", "מן", "הדם", "אימר", "כי", "היכי", "דמדם", "לא", "פסקה", "מקושי", "נמי", "לא", "פסקה", "והא", "תונבא", "בעלמא", "הוא", "דנקט", "לה", "קמ\"ל"]
def paragraph16 : List String := ["תנן", "קשתה", "שלשה", "ימים", "בתוך", "אחד", "עשר", "יום", "ושפתה", "מעת", "לעת", "וילדה", "הרי", "זו", "יולדת", "בזוב"]
def paragraph17 : List String := ["היכי", "דמי", "אילימא", "כדקתני", "למה", "לי", "שלש", "בתרי", "בקושי", "וחד", "בשופי", "סגי"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17
abbrev zavaBirth (restedPain restedBlood : Bool) : Bool := restedPain
abbrev daysOfLabor (hard easy : Nat) : Nat := hard + easy

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 3).take 1 = ["חסדא"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 13).take 6 = ["אבל", "מן", "הצער", "ולא", "מן", "הדם"]) ∧
    (zavaBirth true true = true ∧ zavaBirth true false = true ∧ zavaBirth false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence  :
    (inPassage «rav-chisda» = true ∧
     (words.drop 59).take 5 = ["בתרי", "בקושי", "וחד", "בשופי", "סגי"]) ∧
    (daysOfLabor 2 1 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RestFromPainsOnlyAndThreeDays
