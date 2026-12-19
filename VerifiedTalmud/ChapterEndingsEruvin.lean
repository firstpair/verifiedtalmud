import VerifiedTalmud.ChapterConcordance

/-!
Chapter boundaries in Eruvin, in reading order. The first and last
quotations in each entry come from separate source addresses. Numbering
starts at the first paragraph of this tractate, including each closing.
Only the closing is the subject of the entry. The opening is a witness.
-/
namespace Talmud.ChapterEndingsEruvin
open Catalog ChapterConcordance

def lengths : List Nat := [591, 371, 455, 426, 315, 456, 223, 233, 190, 386]

/-- Eruvin 2a:1 through 17b:14. An alley. -/
def opening1 : List String := ["מתני׳", "מבוי", "שהוא", "גבוה", "למעלה", "מעשרים", "אמה", "ימעט", "ר'"]
def closing1 : List String := ["הדרן", "עלך", "מבוי"]

theorem chapter1 (n : Nat) :
    (closing1.take 2 = ["הדרן", "עלך"] ∧
     heading closing1 = ["מבוי"] ∧
     heading closing1 = (opening1.drop 1).take 1) ∧
    (chapterAt lengths n = some 1 ↔ 0 < n ∧ n ≤ 591) := by
  exact ⟨by decide, bounds lengths 0 0 591 n (by decide) (by decide)⟩

/-- Eruvin 17b:15 through 26b:16. Making partitions. -/
def opening2 : List String := ["מתני׳", "עושין", "פסין", "לביראות"]
def closing2 : List String := ["הדרן", "עלך", "עושין", "פסין"]

theorem chapter2 (n : Nat) :
    (closing2.take 2 = ["הדרן", "עלך"] ∧
     heading closing2 = ["עושין", "פסין"] ∧
     heading closing2 = (opening2.drop 1).take 2) ∧
    (chapterAt lengths n = some 2 ↔ 591 < n ∧ n ≤ 962) := by
  exact ⟨by decide, bounds lengths 1 591 962 n (by decide) (by decide)⟩

/-- Eruvin 26b:17 through 41b:5. With what may one establish an eruv?. -/
def opening3 : List String := ["מתני׳", "בכל", "מערבין", "ומשתתפין", "חוץ", "מן", "המים", "ומן", "המלח"]
def closing3 : List String := ["הדרן", "עלך", "בכל", "מערבין"]

theorem chapter3 (n : Nat) :
    (closing3.take 2 = ["הדרן", "עלך"] ∧
     heading closing3 = ["בכל", "מערבין"] ∧
     heading closing3 = (opening3.drop 1).take 2) ∧
    (chapterAt lengths n = some 3 ↔ 962 < n ∧ n ≤ 1417) := by
  exact ⟨by decide, bounds lengths 2 962 1417 n (by decide) (by decide)⟩

/-- Eruvin 41b:6 through 52b:15. One whom they took outside the boundary. -/
def opening4 : List String := ["מתני׳", "מי", "שהוציאוהו", "נכרים", "או", "רוח", "רעה", "אין", "לו"]
def closing4 : List String := ["הדרן", "עלך", "מי", "שהוציוהו"]

theorem chapter4 (n : Nat) :
    (closing4.take 2 = ["הדרן", "עלך"] ∧
     heading closing4 = ["מי", "שהוציוהו"] ∧
     (opening4.drop 1).take 2 = ["מי", "שהוציאוהו"] ∧
     heading closing4 ≠ (opening4.drop 1).take 2) ∧
    (chapterAt lengths n = some 4 ↔ 1417 < n ∧ n ≤ 1843) := by
  exact ⟨by decide, bounds lengths 3 1417 1843 n (by decide) (by decide)⟩

/-- Eruvin 52b:16 through 61b:10. How does one extend a town?. -/
def opening5 : List String := ["מתני׳", "כיצד", "מעברין", "את", "הערים", "בית", "נכנס", "בית", "יוצא"]
def closing5 : List String := ["הדרן", "עלך", "כיצד", "מעברין"]

theorem chapter5 (n : Nat) :
    (closing5.take 2 = ["הדרן", "עלך"] ∧
     heading closing5 = ["כיצד", "מעברין"] ∧
     heading closing5 = (opening5.drop 1).take 2) ∧
    (chapterAt lengths n = some 5 ↔ 1843 < n ∧ n ≤ 2158) := by
  exact ⟨by decide, bounds lengths 4 1843 2158 n (by decide) (by decide)⟩

/-- Eruvin 61b:11 through 76a:6. One who lives in a courtyard. -/
def opening6 : List String := ["מתני׳", "הדר", "עם", "העכו\"ם", "בחצר", "או", "עם", "מי", "שאינו"]
def closing6 : List String := ["הדרן", "עלך", "הדר"]

theorem chapter6 (n : Nat) :
    (closing6.take 2 = ["הדרן", "עלך"] ∧
     heading closing6 = ["הדר"] ∧
     heading closing6 = (opening6.drop 1).take 1) ∧
    (chapterAt lengths n = some 6 ↔ 2158 < n ∧ n ≤ 2614) := by
  exact ⟨by decide, bounds lengths 5 2158 2614 n (by decide) (by decide)⟩

/-- Eruvin 76a:7 through 82a:9. A window. -/
def opening7 : List String := ["מתני׳", "חלון", "שבין", "ב'", "חצירות", "ד'", "על", "ד'", "בתוך"]
def closing7 : List String := ["הדרן", "עלך", "חלון"]

theorem chapter7 (n : Nat) :
    (closing7.take 2 = ["הדרן", "עלך"] ∧
     heading closing7 = ["חלון"] ∧
     heading closing7 = (opening7.drop 1).take 1) ∧
    (chapterAt lengths n = some 7 ↔ 2614 < n ∧ n ≤ 2837) := by
  exact ⟨by decide, bounds lengths 6 2614 2837 n (by decide) (by decide)⟩

/-- Eruvin 82a:10 through 89a:3. How does one join courtyards?. -/
def opening8 : List String := ["מתני׳", "כיצד", "משתתפין", "בתחומין", "מניח", "את", "החבית", "ואומר", "הרי"]
def closing8 : List String := ["הדרן", "עלך", "כיצד", "משתתפין"]

theorem chapter8 (n : Nat) :
    (closing8.take 2 = ["הדרן", "עלך"] ∧
     heading closing8 = ["כיצד", "משתתפין"] ∧
     heading closing8 = (opening8.drop 1).take 2) ∧
    (chapterAt lengths n = some 8 ↔ 2837 < n ∧ n ≤ 3070) := by
  exact ⟨by decide, bounds lengths 7 2837 3070 n (by decide) (by decide)⟩

/-- Eruvin 89a:4 through 95a:21. All rooftops. -/
def opening9 : List String := ["מתני׳", "כל", "גגות", "העיר", "רשות", "אחת", "ובלבד", "שלא", "יהא"]
def closing9 : List String := ["הדרן", "עלך", "כל", "גגות"]

theorem chapter9 (n : Nat) :
    (closing9.take 2 = ["הדרן", "עלך"] ∧
     heading closing9 = ["כל", "גגות"] ∧
     heading closing9 = (opening9.drop 1).take 2) ∧
    (chapterAt lengths n = some 9 ↔ 3070 < n ∧ n ≤ 3260) := by
  exact ⟨by decide, bounds lengths 8 3070 3260 n (by decide) (by decide)⟩

/-- Eruvin 95a:22 through 105a:12. One who finds tefillin. -/
def opening10 : List String := ["מתני׳", "המוצא", "תפילין", "מכניסן", "זוג", "זוג", "ר\"ג", "אומר", "שנים"]
def closing10 : List String := ["הדרן", "עלך", "המוצא", "תפילין", "וסליקא", "לה", "מסכת", "עירובין"]

theorem chapter10 (n : Nat) :
    (closing10.take 2 = ["הדרן", "עלך"] ∧
     heading closing10 = ["המוצא", "תפילין"] ∧
     heading closing10 = (opening10.drop 1).take 2 ∧
     closing10.drop 4 = ["וסליקא", "לה", "מסכת", "עירובין"]) ∧
    (chapterAt lengths n = some 10 ↔ 3260 < n ∧ n ≤ 3646) := by
  exact ⟨by decide, bounds lengths 9 3260 3646 n (by decide) (by decide)⟩

end Talmud.ChapterEndingsEruvin
