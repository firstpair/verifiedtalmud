import VerifiedTalmud.ChapterConcordance

/-!
Chapter boundaries in Megillah, in reading order. The first and last
quotations in each entry come from separate source addresses. Numbering
starts at the first paragraph of this tractate, including each closing.
Only the closing is the subject of the entry. The opening is a witness.
-/
namespace Talmud.ChapterEndingsMegillah
open Catalog ChapterConcordance

def lengths : List Nat := [620, 153, 177, 263]

/-- Megillah 2a:1 through 17a:8. The scroll is read. -/
def opening1 : List String := ["מתני׳", "מגילה", "נקראת", "בי\"א", "בי\"ב", "בי\"ג", "בי\"ד", "בט\"ו", "לא"]
def closing1 : List String := ["הדרן", "עלך", "מגילה", "נקראת"]

theorem chapter1 (n : Nat) :
    (closing1.take 2 = ["הדרן", "עלך"] ∧
     heading closing1 = ["מגילה", "נקראת"] ∧
     heading closing1 = (opening1.drop 1).take 2) ∧
    (chapterAt lengths n = some 1 ↔ 0 < n ∧ n ≤ 620) := by
  exact ⟨by decide, bounds lengths 0 0 620 n (by decide) (by decide)⟩

/-- Megillah 17a:9 through 21a:9. One who reads out of order. -/
def opening2 : List String := ["מתני׳", "הקורא", "את", "המגילה", "למפרע", "לא", "יצא", "קראה", "על"]
def closing2 : List String := ["הדרן", "עלך", "הקורא", "למפרע"]

theorem chapter2 (n : Nat) :
    (closing2.take 2 = ["הדרן", "עלך"] ∧
     heading closing2 = ["הקורא", "למפרע"] ∧
     (opening2.drop 1).take 4 = ["הקורא", "את", "המגילה", "למפרע"] ∧
     heading closing2 ≠ (opening2.drop 1).take 2) ∧
    (chapterAt lengths n = some 2 ↔ 620 < n ∧ n ≤ 773) := by
  exact ⟨by decide, bounds lengths 1 620 773 n (by decide) (by decide)⟩

/-- Megillah 21a:10 through 25b:19. One who reads the scroll standing. -/
def opening3 : List String := ["מתני׳", "הקורא", "את", "המגילה", "עומד", "ויושב", "קראה", "אחד", "קראוה"]
def closing3 : List String := ["הדרן", "עלך", "הקורא", "את", "המגילה", "עומד"]

theorem chapter3 (n : Nat) :
    (closing3.take 2 = ["הדרן", "עלך"] ∧
     heading closing3 = ["הקורא", "את", "המגילה", "עומד"] ∧
     heading closing3 = (opening3.drop 1).take 4) ∧
    (chapterAt lengths n = some 3 ↔ 773 < n ∧ n ≤ 950) := by
  exact ⟨by decide, bounds lengths 2 773 950 n (by decide) (by decide)⟩

/-- Megillah 25b:20 through 32a:18. The townspeople. -/
def opening4 : List String := ["מתני׳", "בני", "העיר", "שמכרו", "רחובה", "של", "עיר", "לוקחין", "בדמיו"]
def closing4 : List String := ["הדרן", "עלך", "בני", "העיר", "וסליקא", "לה", "מסכת", "מגילה"]

theorem chapter4 (n : Nat) :
    (closing4.take 2 = ["הדרן", "עלך"] ∧
     heading closing4 = ["בני", "העיר"] ∧
     heading closing4 = (opening4.drop 1).take 2 ∧
     closing4.drop 4 = ["וסליקא", "לה", "מסכת", "מגילה"]) ∧
    (chapterAt lengths n = some 4 ↔ 950 < n ∧ n ≤ 1213) := by
  exact ⟨by decide, bounds lengths 3 950 1213 n (by decide) (by decide)⟩

end Talmud.ChapterEndingsMegillah
