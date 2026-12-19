import VerifiedTalmud.ChapterConcordance

/-!
Chapter boundaries in Sanhedrin, in reading order. The first and last
quotations in each entry come from separate source addresses. Numbering
starts at the first paragraph of this tractate, including each closing.
Only the closing is the subject of the entry. The opening is a witness.
-/
namespace Talmud.ChapterEndingsSanhedrin
open Catalog ChapterConcordance

def lengths : List Nat := [447, 192, 467, 269, 96, 265, 851, 234, 296, 231, 823]

/-- Sanhedrin 2a:1 through 18a:4. Monetary cases. -/
def opening1 : List String := ["מתני׳", "דיני", "ממונות", "בשלשה", "גזילות", "וחבלות", "בשלשה", "נזק", "וחצי"]
def closing1 : List String := ["הדרן", "עלך", "דיני", "ממונות"]

theorem chapter1 (n : Nat) :
    (closing1.take 2 = ["הדרן", "עלך"] ∧
     heading closing1 = ["דיני", "ממונות"] ∧
     heading closing1 = (opening1.drop 1).take 2) ∧
    (chapterAt lengths n = some 1 ↔ 0 < n ∧ n ≤ 447) := by
  exact ⟨by decide, bounds lengths 0 0 447 n (by decide) (by decide)⟩

/-- Sanhedrin 18a:5 through 22b:23. The high priest. -/
def opening2 : List String := ["מתני׳", "כהן", "גדול", "דן", "ודנין", "אותו", "מעיד", "ומעידין", "אותו"]
def closing2 : List String := ["הדרן", "עלך", "כהן", "גדול"]

theorem chapter2 (n : Nat) :
    (closing2.take 2 = ["הדרן", "עלך"] ∧
     heading closing2 = ["כהן", "גדול"] ∧
     heading closing2 = (opening2.drop 1).take 2) ∧
    (chapterAt lengths n = some 2 ↔ 447 < n ∧ n ≤ 639) := by
  exact ⟨by decide, bounds lengths 1 447 639 n (by decide) (by decide)⟩

/-- Sanhedrin 23a:1 through 31b:21. Each chooses a judge. -/
def opening3 : List String := ["מתני׳", "דיני", "ממונות", "בשלשה", "זה", "בורר", "לו", "אחד", "וזה"]
def closing3 : List String := ["הדרן", "עלך", "זה", "בורר"]

theorem chapter3 (n : Nat) :
    (closing3.take 2 = ["הדרן", "עלך"] ∧
     heading closing3 = ["זה", "בורר"] ∧
     heading closing3 = (opening3.drop 4).take 2) ∧
    (chapterAt lengths n = some 3 ↔ 639 < n ∧ n ≤ 1106) := by
  exact ⟨by decide, bounds lengths 2 639 1106 n (by decide) (by decide)⟩

/-- Sanhedrin 32a:1 through 39b:22. Monetary cases alike. -/
def opening4 : List String := ["מתני׳", "אחד", "דיני", "ממונות", "ואחד", "דיני", "נפשות", "בדרישה", "ובחקירה"]
def closing4 : List String := ["הדרן", "עלך", "אחד", "דיני", "ממונות"]

theorem chapter4 (n : Nat) :
    (closing4.take 2 = ["הדרן", "עלך"] ∧
     heading closing4 = ["אחד", "דיני", "ממונות"] ∧
     heading closing4 = (opening4.drop 1).take 3) ∧
    (chapterAt lengths n = some 4 ↔ 1106 < n ∧ n ≤ 1375) := by
  exact ⟨by decide, bounds lengths 3 1106 1375 n (by decide) (by decide)⟩

/-- Sanhedrin 40a:1 through 42a:20. They would examine the witnesses. -/
def opening5 : List String := ["מתני׳", "היו", "בודקין", "אותן", "בשבע", "חקירות", "באיזו", "שבוע", "באיזו"]
def closing5 : List String := ["הדרן", "עלך", "היו", "בודקין"]

theorem chapter5 (n : Nat) :
    (closing5.take 2 = ["הדרן", "עלך"] ∧
     heading closing5 = ["היו", "בודקין"] ∧
     heading closing5 = (opening5.drop 1).take 2) ∧
    (chapterAt lengths n = some 5 ↔ 1375 < n ∧ n ≤ 1471) := by
  exact ⟨by decide, bounds lengths 4 1375 1471 n (by decide) (by decide)⟩

/-- Sanhedrin 42b:1 through 49a:17. The verdict was reached. -/
def opening6 : List String := ["מתני׳", "נגמר", "הדין", "מוציאין", "אותו", "לסוקלו", "בית", "הסקילה", "היה"]
def closing6 : List String := ["הדרן", "עלך", "נגמר", "הדין"]

theorem chapter6 (n : Nat) :
    (closing6.take 2 = ["הדרן", "עלך"] ∧
     heading closing6 = ["נגמר", "הדין"] ∧
     heading closing6 = (opening6.drop 1).take 2) ∧
    (chapterAt lengths n = some 6 ↔ 1471 < n ∧ n ≤ 1736) := by
  exact ⟨by decide, bounds lengths 5 1471 1736 n (by decide) (by decide)⟩

/-- Sanhedrin 49b:1 through 68a:13. Four modes of execution. -/
def opening7 : List String := ["מתני׳", "ארבע", "מיתות", "נמסרו", "לבית", "דין", "סקילה", "שריפה", "הרג"]
def closing7 : List String := ["הדרן", "עלך", "ארבע", "מיתות"]

theorem chapter7 (n : Nat) :
    (closing7.take 2 = ["הדרן", "עלך"] ∧
     heading closing7 = ["ארבע", "מיתות"] ∧
     heading closing7 = (opening7.drop 1).take 2) ∧
    (chapterAt lengths n = some 7 ↔ 1736 < n ∧ n ≤ 2587) := by
  exact ⟨by decide, bounds lengths 6 1736 2587 n (by decide) (by decide)⟩

/-- Sanhedrin 68b:1 through 75a:6. The stubborn and rebellious son. -/
def opening8 : List String := ["מתני׳", "בן", "סורר", "ומורה", "מאימתי", "נעשה", "בן", "סורר", "ומורה"]
def closing8 : List String := ["הדרן", "עלך", "בן", "סורר", "ומורה"]

theorem chapter8 (n : Nat) :
    (closing8.take 2 = ["הדרן", "עלך"] ∧
     heading closing8 = ["בן", "סורר", "ומורה"] ∧
     heading closing8 = (opening8.drop 1).take 3) ∧
    (chapterAt lengths n = some 8 ↔ 2587 < n ∧ n ≤ 2821) := by
  exact ⟨by decide, bounds lengths 7 2587 2821 n (by decide) (by decide)⟩

/-- Sanhedrin 75a:7 through 84a:18. Those sentenced to burning. -/
def opening9 : List String := ["מתני׳", "ואלו", "הן", "הנשרפין", "הבא", "על", "אשה", "ובתה", "ובת"]
def closing9 : List String := ["הדרן", "עלך", "אלו", "הן", "הנשרפין"]

theorem chapter9 (n : Nat) :
    (closing9.take 2 = ["הדרן", "עלך"] ∧
     heading closing9 = ["אלו", "הן", "הנשרפין"] ∧
     (opening9.drop 1).take 3 = ["ואלו", "הן", "הנשרפין"] ∧
     heading closing9 ≠ (opening9.drop 1).take 3) ∧
    (chapterAt lengths n = some 9 ↔ 2821 < n ∧ n ≤ 3117) := by
  exact ⟨by decide, bounds lengths 8 2821 3117 n (by decide) (by decide)⟩

/-- Sanhedrin 84b:1 through 90a:14. Those sentenced to strangulation. -/
def opening10 : List String := ["מתני׳", "אלו", "הן", "הנחנקין", "המכה", "אביו", "ואמו", "וגונב", "נפש"]
def closing10 : List String := ["הדרן", "עלך", "אלו", "הן", "הנחנקין"]

theorem chapter10 (n : Nat) :
    (closing10.take 2 = ["הדרן", "עלך"] ∧
     heading closing10 = ["אלו", "הן", "הנחנקין"] ∧
     heading closing10 = (opening10.drop 1).take 3) ∧
    (chapterAt lengths n = some 10 ↔ 3117 < n ∧ n ≤ 3348) := by
  exact ⟨by decide, bounds lengths 9 3117 3348 n (by decide) (by decide)⟩

/-- Sanhedrin 90a:15 through 113b:4. All Israel have a share. -/
def opening11 : List String := ["מתני׳", "כל", "ישראל", "יש", "להם", "חלק", "לעולם", "הבא", "שנאמר"]
def closing11 : List String := ["הדרן", "עלך", "כל", "ישראל", "יש", "להם", "חלק", "וסליקא", "לה", "מסכת", "סנהדרין"]

theorem chapter11 (n : Nat) :
    (closing11.take 2 = ["הדרן", "עלך"] ∧
     heading closing11 = ["כל", "ישראל", "יש", "להם", "חלק"] ∧
     heading closing11 = (opening11.drop 1).take 5 ∧
     closing11.drop 7 = ["וסליקא", "לה", "מסכת", "סנהדרין"]) ∧
    (chapterAt lengths n = some 11 ↔ 3348 < n ∧ n ≤ 4171) := by
  exact ⟨by decide, bounds lengths 10 3348 4171 n (by decide) (by decide)⟩

end Talmud.ChapterEndingsSanhedrin
