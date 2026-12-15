import VerifiedTalmud.Catalog
/-! 80a:3–6. Compare the final seven words after the distinct factual premises. Verify the exact shared conclusion while preserving the distinction between the two rival-wife cases. -/
namespace Talmud.SharedFormulaForThreeRemarriages
open Catalog

def paragraph3 : List String := ["שינה", "שמו", "ושמה", "שם", "עירו", "ושם", "עירה", "תצא", "מזה", "ומזה", "וכל", "הדרכים", "האלו", "בה"]
def paragraph4 : List String := ["כל", "עריות", "שאמרו", "צרותיהן", "מותרות"]
def paragraph5 : List String := ["הלכו", "הצרות", "האלו", "ונישאו", "ונמצאו", "אלו", "איילונית", "תצא", "מזה", "ומזה", "וכל", "הדרכים", "האלו", "בה"]
def paragraph6 : List String := ["הכונס", "את", "יבמתו", "והלכה", "צרתה", "ונישאת", "לאחר", "ונמצאת", "זו", "שהיתה", "איילונית", "תצא", "מזה", "ומזה", "וכל", "הדרכים", "האלו", "בה"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6
abbrev endingOf (xs : List String) := xs.drop (xs.length - 7)

theorem textualCase  :
    ((words.drop 0).take 14 = ["שינה", "שמו", "ושמה", "שם", "עירו", "ושם", "עירה", "תצא", "מזה", "ומזה", "וכל", "הדרכים", "האלו", "בה"] ∧
     (words.drop 23).take 10 = ["ונמצאו", "אלו", "איילונית", "תצא", "מזה", "ומזה", "וכל", "הדרכים", "האלו", "בה"]) ∧
    (endingOf paragraph3 = endingOf paragraph5 ∧ (endingOf paragraph3).length = 7) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 33).take 7 = ["הכונס", "את", "יבמתו", "והלכה", "צרתה", "ונישאת", "לאחר"] ∧
     (words.drop 40).take 11 = ["ונמצאת", "זו", "שהיתה", "איילונית", "תצא", "מזה", "ומזה", "וכל", "הדרכים", "האלו", "בה"]) ∧
    (endingOf paragraph6 = endingOf paragraph5 ∧ paragraph6 ≠ paragraph5) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SharedFormulaForThreeRemarriages
