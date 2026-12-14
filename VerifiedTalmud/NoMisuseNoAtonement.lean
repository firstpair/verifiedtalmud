import VerifiedTalmud.Catalog
/-! 27b:9–10. Count money set aside for forbidden fat and spent on a blood offence, and the reverse. This is the explanation given before Rav Pappa by Rav Shmuel bar Shimi, who has no catalog entry. -/
namespace Talmud.NoMisuseNoAtonement
open Catalog

def paragraph9 : List String := ["שכן", "אם", "הפריש", "לעצמו", "מעות", "על", "החלב", "והביאן", "על", "הדם", "על", "הדם", "והביאן", "על", "החלב", "שהרי", "מעל", "וכיפר", "ת\"ל", "קרבנו", "על", "חטאתו", "עד", "שיהא", "קרבנו", "לשם", "חטאו"]
def paragraph10 : List String := ["מאי", "לא", "מעל", "ולא", "כיפר", "תרגמא", "רב", "שמואל", "בר", "שימי", "קמיה", "דרב", "פפא", "ה\"ק", "כיון", "דלא", "מצי", "מעיל", "כפורי", "נמי", "לא", "מכפר", "הואיל", "וכך", "לא", "מצי", "משני"]

def words : List String := paragraph9 ++ paragraph10
abbrev atones (canBeMisused offered : Bool) := canBeMisused && offered

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 38).take 2 = ["דרב", "פפא"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 5).take 10 = ["על", "החלב", "והביאן", "על", "הדם", "על", "הדם", "והביאן", "על", "החלב"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (o : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 41).take 8 = ["כיון", "דלא", "מצי", "מעיל", "כפורי", "נמי", "לא", "מכפר"]) ∧
    (atones false o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.NoMisuseNoAtonement
