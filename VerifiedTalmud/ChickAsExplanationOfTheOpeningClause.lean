import VerifiedTalmud.Catalog
/-! 98a:1–5. Compare a separate opening about an egg without a chick with the reading that the closing case explains it. Fix the other mixing conditions. Both readings retain the imparted-flavor test for the stated example. -/
namespace Talmud.ChickAsExplanationOfTheOpeningClause
open Catalog

def paragraph1 : List String := ["בביצת", "אפרוח", "אבל", "טמאה", "לא"]
def paragraph2 : List String := ["איתיביה", "ביצים", "טהורות", "ששלקן", "עם", "ביצים", "טמאות", "אם", "יש", "בהן", "בנותן", "טעם", "כולן", "אסורות", "הכא", "נמי", "בביצת", "אפרוח", "ואמאי", "קרי", "לה", "טמאה", "כיון", "דאית", "בה", "אפרוח", "קרי", "לה", "טמאה"]
def paragraph3 : List String := ["והא", "מדקתני", "סיפא", "ביצים", "ששלקן", "ונמצא", "אפרוח", "באחת", "מהן", "אם", "יש", "בהן", "בנותן", "טעם", "כולן", "אסורות", "מכלל", "דרישא", "דלית", "בה", "אפרוח", "עסקינן"]
def paragraph4 : List String := ["פירושי", "קא", "מפרש", "ביצים", "טהורות", "ששלקן", "עם", "ביצים", "טמאות", "אם", "יש", "בהן", "בנותן", "טעם", "כולן", "אסורות", "כיצד", "כגון", "ששלקן", "ונמצא", "אפרוח", "באחת", "מהן"]
def paragraph5 : List String := ["ה\"נ", "מסתברא", "דאי", "ס\"ד", "רישא", "דלית", "בה", "אפרוח", "השתא", "דלית", "בה", "אפרוח", "אסורה", "דאית", "בה", "אפרוח", "מיבעיא"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
abbrev mixtureBar (chick flavor explains : Bool) := flavor && (chick || !explains)

theorem textualCase (c f : Bool) :
    ((words.drop 12).take 7 = ["אם", "יש", "בהן", "בנותן", "טעם", "כולן", "אסורות"] ∧
     (words.drop 50).take 6 = ["מכלל", "דרישא", "דלית", "בה", "אפרוח", "עסקינן"]) ∧
    (mixtureBar c f false ≠ mixtureBar c f true ↔ c = false ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases f <;> decide

theorem consequence (f : Bool) :
    ((words.drop 56).take 3 = ["פירושי", "קא", "מפרש"] ∧
     (words.drop 72).take 7 = ["כיצד", "כגון", "ששלקן", "ונמצא", "אפרוח", "באחת", "מהן"]) ∧
    (mixtureBar true f true = mixtureBar true f false ∧ mixtureBar true f true = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.ChickAsExplanationOfTheOpeningClause
