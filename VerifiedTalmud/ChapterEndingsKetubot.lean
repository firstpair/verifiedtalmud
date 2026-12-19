import VerifiedTalmud.ChapterConcordance

/-!
Chapter boundaries in Ketubot, in reading order. The first and last
quotations in each entry come from separate source addresses. Numbering
starts at the first paragraph of this tractate, including each closing.
Only the closing is the subject of the entry. The opening is a witness.
-/
namespace Talmud.ChapterEndingsKetubot
open Catalog ChapterConcordance

def lengths : List Nat := [364, 328, 259, 369, 300, 128, 203, 129, 202, 169, 188, 138, 261]

/-- Ketubot 2a:1 through 15b:11. A virgin marries. -/
def opening1 : List String := ["מתני׳", "בתולה", "נשאת", "ליום", "הרביעי", "ואלמנה", "ליום", "החמישי", "שפעמים"]
def closing1 : List String := ["הדרן", "עלך", "בתולה", "נשאת"]

theorem chapter1 (n : Nat) :
    (closing1.take 2 = ["הדרן", "עלך"] ∧
     heading closing1 = ["בתולה", "נשאת"] ∧
     heading closing1 = (opening1.drop 1).take 2) ∧
    (chapterAt lengths n = some 1 ↔ 0 < n ∧ n ≤ 364) := by
  exact ⟨by decide, bounds lengths 0 0 364 n (by decide) (by decide)⟩

/-- Ketubot 15b:12 through 28b:14. A woman who was widowed. -/
def opening2 : List String := ["מתני׳", "האשה", "שנתארמלה", "או", "שנתגרשה", "היא", "אומרת", "בתולה", "נשאתני"]
def closing2 : List String := ["הדרן", "עלך", "האשה", "שנתארמלה"]

theorem chapter2 (n : Nat) :
    (closing2.take 2 = ["הדרן", "עלך"] ∧
     heading closing2 = ["האשה", "שנתארמלה"] ∧
     heading closing2 = (opening2.drop 1).take 2) ∧
    (chapterAt lengths n = some 2 ↔ 364 < n ∧ n ≤ 692) := by
  exact ⟨by decide, bounds lengths 1 364 692 n (by decide) (by decide)⟩

/-- Ketubot 29a:1 through 41b:10. These young women. -/
def opening3 : List String := ["מתני׳", "אלו", "נערות", "שיש", "להן", "קנס", "הבא", "על", "הממזרת"]
def closing3 : List String := ["הדרן", "עלך", "אלו", "נערות"]

theorem chapter3 (n : Nat) :
    (closing3.take 2 = ["הדרן", "עלך"] ∧
     heading closing3 = ["אלו", "נערות"] ∧
     heading closing3 = (opening3.drop 1).take 2) ∧
    (chapterAt lengths n = some 3 ↔ 692 < n ∧ n ≤ 951) := by
  exact ⟨by decide, bounds lengths 2 692 951 n (by decide) (by decide)⟩

/-- Ketubot 41b:11 through 54b:5. A young woman. -/
def opening4 : List String := ["מתני׳", "נערה", "שנתפתתה", "בושתה", "ופגמה", "וקנסה", "של", "אביה", "והצער"]
def closing4 : List String := ["הדרן", "עלך", "נערה"]

theorem chapter4 (n : Nat) :
    (closing4.take 2 = ["הדרן", "עלך"] ∧
     heading closing4 = ["נערה"] ∧
     heading closing4 = (opening4.drop 1).take 1) ∧
    (chapterAt lengths n = some 4 ↔ 951 < n ∧ n ≤ 1320) := by
  exact ⟨by decide, bounds lengths 3 951 1320 n (by decide) (by decide)⟩

/-- Ketubot 54b:6 through 65b:12. Even though. -/
def opening5 : List String := ["מתני׳", "אף", "על", "פי", "שאמרו", "בתולה", "גובה", "מאתים", "ואלמנה"]
def closing5 : List String := ["הדרן", "עלך", "אף", "על", "פי"]

theorem chapter5 (n : Nat) :
    (closing5.take 2 = ["הדרן", "עלך"] ∧
     heading closing5 = ["אף", "על", "פי"] ∧
     heading closing5 = (opening5.drop 1).take 3) ∧
    (chapterAt lengths n = some 5 ↔ 1320 < n ∧ n ≤ 1620) := by
  exact ⟨by decide, bounds lengths 4 1320 1620 n (by decide) (by decide)⟩

/-- Ketubot 65b:13 through 70a:6. What a woman finds. -/
def opening6 : List String := ["מתני׳", "מציאת", "האשה", "ומעשה", "ידיה", "לבעלה", "וירושתה", "הוא", "אוכל"]
def closing6 : List String := ["הדרן", "עלך", "מציאת", "האשה"]

theorem chapter6 (n : Nat) :
    (closing6.take 2 = ["הדרן", "עלך"] ∧
     heading closing6 = ["מציאת", "האשה"] ∧
     heading closing6 = (opening6.drop 1).take 2) ∧
    (chapterAt lengths n = some 6 ↔ 1620 < n ∧ n ≤ 1748) := by
  exact ⟨by decide, bounds lengths 5 1620 1748 n (by decide) (by decide)⟩

/-- Ketubot 70a:7 through 77b:14. One who places his wife under a vow. -/
def opening7 : List String := ["מתני׳", "המדיר", "את", "אשתו", "מליהנות", "לו", "עד", "ל'", "יום"]
def closing7 : List String := ["הדרן", "עלך", "המדיר", "את", "אשתו"]

theorem chapter7 (n : Nat) :
    (closing7.take 2 = ["הדרן", "עלך"] ∧
     heading closing7 = ["המדיר", "את", "אשתו"] ∧
     heading closing7 = (opening7.drop 1).take 3) ∧
    (chapterAt lengths n = some 7 ↔ 1748 < n ∧ n ≤ 1951) := by
  exact ⟨by decide, bounds lengths 6 1748 1951 n (by decide) (by decide)⟩

/-- Ketubot 78a:1 through 82b:14. The woman. -/
def opening8 : List String := ["מתני׳", "האשה", "שנפלו", "לה", "נכסים", "עד", "שלא", "תתארס", "מודים"]
def closing8 : List String := ["הדרן", "עלך", "האשה"]

theorem chapter8 (n : Nat) :
    (closing8.take 2 = ["הדרן", "עלך"] ∧
     heading closing8 = ["האשה"] ∧
     heading closing8 = (opening8.drop 1).take 1) ∧
    (chapterAt lengths n = some 8 ↔ 1951 < n ∧ n ≤ 2080) := by
  exact ⟨by decide, bounds lengths 7 1951 2080 n (by decide) (by decide)⟩

/-- Ketubot 83a:1 through 90a:7. One who writes to his wife. -/
def opening9 : List String := ["מתני׳", "הכותב", "לאשתו", "דין", "ודברים", "אין", "לי", "בנכסיך", "הרי"]
def closing9 : List String := ["הדרן", "עלך", "הכותב", "לאשתו"]

theorem chapter9 (n : Nat) :
    (closing9.take 2 = ["הדרן", "עלך"] ∧
     heading closing9 = ["הכותב", "לאשתו"] ∧
     heading closing9 = (opening9.drop 1).take 2) ∧
    (chapterAt lengths n = some 9 ↔ 2080 < n ∧ n ≤ 2282) := by
  exact ⟨by decide, bounds lengths 8 2080 2282 n (by decide) (by decide)⟩

/-- Ketubot 90a:8 through 95b:14. One who was married. -/
def opening10 : List String := ["מתני׳", "מי", "שהיה", "נשוי", "שתי", "נשים", "ומת", "הראשונה", "קודמת"]
def closing10 : List String := ["הדרן", "עלך", "מי", "שהיה", "נשוי"]

theorem chapter10 (n : Nat) :
    (closing10.take 2 = ["הדרן", "עלך"] ∧
     heading closing10 = ["מי", "שהיה", "נשוי"] ∧
     heading closing10 = (opening10.drop 1).take 3) ∧
    (chapterAt lengths n = some 10 ↔ 2282 < n ∧ n ≤ 2451) := by
  exact ⟨by decide, bounds lengths 9 2282 2451 n (by decide) (by decide)⟩

/-- Ketubot 95b:15 through 101b:12. A widow receives maintenance. -/
def opening11 : List String := ["מתני׳", "אלמנה", "ניזונת", "מנכסי", "יתומים", "מעשה", "ידיה", "שלהן", "ואין"]
def closing11 : List String := ["הדרן", "עלך", "אלמנה", "ניזונת"]

theorem chapter11 (n : Nat) :
    (closing11.take 2 = ["הדרן", "עלך"] ∧
     heading closing11 = ["אלמנה", "ניזונת"] ∧
     heading closing11 = (opening11.drop 1).take 2) ∧
    (chapterAt lengths n = some 11 ↔ 2451 < n ∧ n ≤ 2639) := by
  exact ⟨by decide, bounds lengths 10 2451 2639 n (by decide) (by decide)⟩

/-- Ketubot 101b:13 through 104b:18. One who marries. -/
def opening12 : List String := ["מתני׳", "הנושא", "את", "האשה", "ופסקה", "עמו", "כדי", "שיזון", "את"]
def closing12 : List String := ["הדרן", "עלך", "הנושא"]

theorem chapter12 (n : Nat) :
    (closing12.take 2 = ["הדרן", "עלך"] ∧
     heading closing12 = ["הנושא"] ∧
     heading closing12 = (opening12.drop 1).take 1) ∧
    (chapterAt lengths n = some 12 ↔ 2639 < n ∧ n ≤ 2777) := by
  exact ⟨by decide, bounds lengths 11 2639 2777 n (by decide) (by decide)⟩

/-- Ketubot 104b:19 through 112b:4. Two judges of decrees. -/
def opening13 : List String := ["מתני׳", "שני", "דייני", "גזירות", "היו", "בירושלים", "אדמון", "וחנן", "בן"]
def closing13 : List String := ["הדרן", "עלך", "שני", "דייני", "גזירות", "וסליקא", "לה", "מסכת", "כתובות"]

theorem chapter13 (n : Nat) :
    (closing13.take 2 = ["הדרן", "עלך"] ∧
     heading closing13 = ["שני", "דייני", "גזירות"] ∧
     heading closing13 = (opening13.drop 1).take 3 ∧
     closing13.drop 5 = ["וסליקא", "לה", "מסכת", "כתובות"]) ∧
    (chapterAt lengths n = some 13 ↔ 2777 < n ∧ n ≤ 3038) := by
  exact ⟨by decide, bounds lengths 12 2777 3038 n (by decide) (by decide)⟩

end Talmud.ChapterEndingsKetubot
