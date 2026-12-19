import VerifiedTalmud.ChapterConcordance

/-!
Chapter boundaries in Gittin, in reading order. The first and last
quotations in each entry come from separate source addresses. Numbering
starts at the first paragraph of this tractate, including each closing.
Only the closing is the subject of the entry. The opening is a witness.
-/
namespace Talmud.ChapterEndingsGittin
open Catalog ChapterConcordance

def lengths : List Nat := [382, 275, 216, 521, 495, 177, 366, 207, 353]

/-- Gittin 2a:1 through 15a:7. One who brings a bill of divorce. -/
def opening1 : List String := ["מתני׳", "המביא", "גט", "ממדינת", "הים", "צריך", "שיאמר", "בפני", "נכתב"]
def closing1 : List String := ["הדרן", "עלך", "המביא", "גט:"]

theorem chapter1 (n : Nat) :
    (closing1.take 2 = ["הדרן", "עלך"] ∧
     heading closing1 = ["המביא", "גט"] ∧
     heading closing1 = (opening1.drop 1).take 2) ∧
    (chapterAt lengths n = some 1 ↔ 0 < n ∧ n ≤ 382) := by
  exact ⟨by decide, bounds lengths 0 0 382 n (by decide) (by decide)⟩

/-- Gittin 15a:8 through 24a:15. One who brings a bill of divorce. -/
def opening2 : List String := ["מתני׳", "המביא", "גט", "ממדינת", "הים", "ואמר", "בפני", "נכתב", "אבל"]
def closing2 : List String := ["הדרן", "עלך", "המביא", "גט:"]

theorem chapter2 (n : Nat) :
    (closing2.take 2 = ["הדרן", "עלך"] ∧
     heading closing2 = ["המביא", "גט"] ∧
     heading closing2 = (opening2.drop 1).take 2) ∧
    (chapterAt lengths n = some 2 ↔ 382 < n ∧ n ≤ 657) := by
  exact ⟨by decide, bounds lengths 1 382 657 n (by decide) (by decide)⟩

/-- Gittin 24a:16 through 32a:2. Every bill of divorce. -/
def opening3 : List String := ["מתני׳", "כל", "גט", "שנכתב", "שלא", "לשום", "אשה", "פסול", "כיצד"]
def closing3 : List String := ["הדרן", "עלך", "כל", "הגט:"]

theorem chapter3 (n : Nat) :
    (closing3.take 2 = ["הדרן", "עלך"] ∧
     heading closing3 = ["כל", "הגט"] ∧
     (opening3.drop 1).take 2 = ["כל", "גט"] ∧
     heading closing3 ≠ (opening3.drop 1).take 2) ∧
    (chapterAt lengths n = some 3 ↔ 657 < n ∧ n ≤ 873) := by
  exact ⟨by decide, bounds lengths 2 657 873 n (by decide) (by decide)⟩

/-- Gittin 32a:3 through 48b:5. One who sends. -/
def opening4 : List String := ["מתני׳", "השולח", "גט", "לאשתו", "והגיע", "בשליח", "או", "ששלח", "אחריו"]
def closing4 : List String := ["הדרן", "עלך", "השולח:"]

theorem chapter4 (n : Nat) :
    (closing4.take 2 = ["הדרן", "עלך"] ∧
     heading closing4 = ["השולח"] ∧
     heading closing4 = (opening4.drop 1).take 1) ∧
    (chapterAt lengths n = some 4 ↔ 873 < n ∧ n ≤ 1394) := by
  exact ⟨by decide, bounds lengths 3 873 1394 n (by decide) (by decide)⟩

/-- Gittin 48b:6 through 62a:17. Those who suffer damage. -/
def opening5 : List String := ["מתני׳", "הניזקין", "שמין", "להן", "בעידית", "ובעל", "חוב", "בבינונית", "וכתובת"]
def closing5 : List String := ["הדרן", "עלך", "הניזקין:"]

theorem chapter5 (n : Nat) :
    (closing5.take 2 = ["הדרן", "עלך"] ∧
     heading closing5 = ["הניזקין"] ∧
     heading closing5 = (opening5.drop 1).take 1) ∧
    (chapterAt lengths n = some 5 ↔ 1394 < n ∧ n ≤ 1889) := by
  exact ⟨by decide, bounds lengths 4 1394 1889 n (by decide) (by decide)⟩

/-- Gittin 62b:1 through 67b:8. One who says. -/
def opening6 : List String := ["מתני׳", "האומר", "התקבל", "גט", "זה", "לאשתי", "או", "הולך", "גט"]
def closing6 : List String := ["הדרן", "עלך", "האומר:"]

theorem chapter6 (n : Nat) :
    (closing6.take 2 = ["הדרן", "עלך"] ∧
     heading closing6 = ["האומר"] ∧
     heading closing6 = (opening6.drop 1).take 1) ∧
    (chapterAt lengths n = some 6 ↔ 1889 < n ∧ n ≤ 2066) := by
  exact ⟨by decide, bounds lengths 5 1889 2066 n (by decide) (by decide)⟩

/-- Gittin 67b:9 through 77a:9. One seized by illness. -/
def opening7 : List String := ["מתני׳", "מי", "שאחזו", "קורדייקוס", "ואמר", "כתבו", "גט", "לאשתי", "לא"]
def closing7 : List String := ["הדרן", "עלך", "מי", "שאחזו:"]

theorem chapter7 (n : Nat) :
    (closing7.take 2 = ["הדרן", "עלך"] ∧
     heading closing7 = ["מי", "שאחזו"] ∧
     heading closing7 = (opening7.drop 1).take 2) ∧
    (chapterAt lengths n = some 7 ↔ 2066 < n ∧ n ≤ 2432) := by
  exact ⟨by decide, bounds lengths 6 2066 2432 n (by decide) (by decide)⟩

/-- Gittin 77a:10 through 82a:6. One who throws. -/
def opening8 : List String := ["מתני׳", "הזורק", "גט", "לאשתו", "והיא", "בתוך", "ביתה", "או", "בתוך"]
def closing8 : List String := ["הדרן", "עלך", "הזורק:"]

theorem chapter8 (n : Nat) :
    (closing8.take 2 = ["הדרן", "עלך"] ∧
     heading closing8 = ["הזורק"] ∧
     heading closing8 = (opening8.drop 1).take 1) ∧
    (chapterAt lengths n = some 8 ↔ 2432 < n ∧ n ≤ 2639) := by
  exact ⟨by decide, bounds lengths 7 2432 2639 n (by decide) (by decide)⟩

/-- Gittin 82a:7 through 90b:8. One who divorces. -/
def opening9 : List String := ["מתני׳", "המגרש", "את", "אשתו", "ואמר", "לה", "הרי", "את", "מותרת"]
def closing9 : List String := ["הדרן", "עלך", "המגרש", "וסליקא", "לה", "מסכת", "גיטין"]

theorem chapter9 (n : Nat) :
    (closing9.take 2 = ["הדרן", "עלך"] ∧
     heading closing9 = ["המגרש"] ∧
     heading closing9 = (opening9.drop 1).take 1 ∧
     closing9.drop 3 = ["וסליקא", "לה", "מסכת", "גיטין"]) ∧
    (chapterAt lengths n = some 9 ↔ 2639 < n ∧ n ≤ 2992) := by
  exact ⟨by decide, bounds lengths 8 2639 2992 n (by decide) (by decide)⟩

end Talmud.ChapterEndingsGittin
