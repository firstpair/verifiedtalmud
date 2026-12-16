import VerifiedTalmud.Catalog
/-! 90a:18. The same two words specify resurrection of the dead in both clauses. The word for measure appears on both sides of the linking term at the close. -/
namespace Talmud.MeasureForMeasureInResurrection
open Catalog

def words : List String := ["גמ׳", "וכל", "כך", "למה", "תנא", "הוא", "כפר", "בתחיית", "המתים", "לפיכך", "לא", "יהיה", "לו", "חלק", "בתחיית", "המתים", "שכל", "מדותיו", "של", "הקב\"ה", "מדה", "כנגד", "מדה"]

abbrev denied157 := (words.drop 7).take 2
abbrev withheld157 := (words.drop 14).take 2

theorem textualCase  :
    ((words.drop 5).take 4 = ["הוא", "כפר", "בתחיית", "המתים"] ∧
     (words.drop 9).take 7 = ["לפיכך", "לא", "יהיה", "לו", "חלק", "בתחיית", "המתים"]) ∧
    (denied157 = ["בתחיית","המתים"] ∧ denied157 = withheld157) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 16).take 7 = ["שכל", "מדותיו", "של", "הקב\"ה", "מדה", "כנגד", "מדה"]) ∧
    (words.drop (words.length - 3) = ["מדה","כנגד","מדה"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MeasureForMeasureInResurrection
