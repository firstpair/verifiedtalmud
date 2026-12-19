import VerifiedTalmud.ChapterConcordance

/-!
Chapter boundaries in Horayot, in reading order. The first and last
quotations in each entry come from separate source addresses. Numbering
starts at the first paragraph of this tractate, including each closing.
Only the closing is the subject of the entry. The opening is a witness.
-/
namespace Talmud.ChapterEndingsHorayot
open Catalog ChapterConcordance

def lengths : List Nat := [181, 99, 171]

/-- Horayot 2a:1 through 6b:10. The court issued a ruling. -/
def opening1 : List String := ["מתני׳", "הורו", "בית", "דין", "לעבור", "על", "אחת", "מכל", "מצות"]
def closing1 : List String := ["הדרן", "עלך", "הורו", "בית", "דין"]

theorem chapter1 (n : Nat) :
    (closing1.take 2 = ["הדרן", "עלך"] ∧
     heading closing1 = ["הורו", "בית", "דין"] ∧
     heading closing1 = (opening1.drop 1).take 3) ∧
    (chapterAt lengths n = some 1 ↔ 0 < n ∧ n ≤ 181) := by
  exact ⟨by decide, bounds lengths 0 0 181 n (by decide) (by decide)⟩

/-- Horayot 6b:11 through 9b:10. The anointed priest issued a ruling. -/
def opening2 : List String := ["מתני׳", "הורה", "כהן", "משיח", "לעצמו", "שוגג", "ועשה", "שוגג", "מביא"]
def closing2 : List String := ["הדרן", "עלך", "הורה", "כהן", "משיח"]

theorem chapter2 (n : Nat) :
    (closing2.take 2 = ["הדרן", "עלך"] ∧
     heading closing2 = ["הורה", "כהן", "משיח"] ∧
     heading closing2 = (opening2.drop 1).take 3) ∧
    (chapterAt lengths n = some 2 ↔ 181 < n ∧ n ≤ 280) := by
  exact ⟨by decide, bounds lengths 1 181 280 n (by decide) (by decide)⟩

/-- Horayot 9b:11 through 14a:7. The anointed priest. -/
def opening3 : List String := ["מתני׳", "כהן", "משיח", "שחטא", "ואח\"כ", "עבר", "ממשיחותו", "וכן", "נשיא"]
def closing3 : List String := ["הדרן", "עלך", "כהן", "משיח", "וסליקא", "לה", "מסכת", "הוריות"]

theorem chapter3 (n : Nat) :
    (closing3.take 2 = ["הדרן", "עלך"] ∧
     heading closing3 = ["כהן", "משיח"] ∧
     heading closing3 = (opening3.drop 1).take 2 ∧
     closing3.drop 4 = ["וסליקא", "לה", "מסכת", "הוריות"]) ∧
    (chapterAt lengths n = some 3 ↔ 280 < n ∧ n ≤ 451) := by
  exact ⟨by decide, bounds lengths 2 280 451 n (by decide) (by decide)⟩

end Talmud.ChapterEndingsHorayot
