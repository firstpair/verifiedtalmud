import VerifiedTalmud.Catalog
/-! 30b:1. Compare placements of the five-letter word. Three is the smallest number inside the column that keeps a strict majority there. Count available positions within the column. With fewer than two positions the text directs the writer to begin the word on the next line. -/
namespace Talmud.LettersInsideTheColumnAndTheNextLine
open Catalog

def words : List String := ["אלא", "שלש", "בתוך", "הדף", "ושתים", "חוץ", "לדף", "נזדמנה", "לו", "תיבה", "בת", "שתי", "אותיות", "לא", "יזרקנה", "לבין", "הדפין", "אלא", "חוזר", "וכותב", "בתחילת", "השיטה"]

abbrev majority178 (inside outside : Nat) := outside < inside
abbrev next178 (room : Nat) := room < 2

theorem textualCase (i o : Nat) :
    ((words.drop 0).take 7 = ["אלא", "שלש", "בתוך", "הדף", "ושתים", "חוץ", "לדף"]) ∧
    (i+o = 5 → (majority178 i o ↔ 3 ≤ i)) := by
  refine ⟨by decide, ?_⟩
  unfold majority178
  omega

theorem consequence (r : Nat) :
    ((words.drop 9).take 13 = ["תיבה", "בת", "שתי", "אותיות", "לא", "יזרקנה", "לבין", "הדפין", "אלא", "חוזר", "וכותב", "בתחילת", "השיטה"]) ∧
    (next178 r ↔ r = 0 ∨ r = 1) := by
  refine ⟨by decide, ?_⟩
  unfold next178
  omega

end Talmud.LettersInsideTheColumnAndTheNextLine
