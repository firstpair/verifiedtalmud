import VerifiedTalmud.ChapterConcordance

/-!
Chapter boundaries in Sotah, in reading order. The first and last
quotations in each entry come from separate source addresses. Numbering
starts at the first paragraph of this tractate, including each closing.
Only the closing is the subject of the entry. The opening is a witness.
-/
namespace Talmud.ChapterEndingsSotah
open Catalog ChapterConcordance

def lengths : List Nat := [491, 159, 123, 94, 120, 31, 312, 78, 227]

/-- Sotah 2a:1 through 14a:11. One who warns his wife. -/
def opening1 : List String := ["מתני׳", "המקנא", "לאשתו", "רבי", "אליעזר", "אומר", "מקנא", "לה", "על"]
def closing1 : List String := ["הדרן", "עלך", "המקנא", "לאשתו"]

theorem chapter1 (n : Nat) :
    (closing1.take 2 = ["הדרן", "עלך"] ∧
     heading closing1 = ["המקנא", "לאשתו"] ∧
     heading closing1 = (opening1.drop 1).take 2) ∧
    (chapterAt lengths n = some 1 ↔ 0 < n ∧ n ≤ 491) := by
  exact ⟨by decide, bounds lengths 0 0 491 n (by decide) (by decide)⟩

/-- Sotah 14a:12 through 19a:6. He would bring her. -/
def opening2 : List String := ["מתני׳", "היה", "מביא", "את", "מנחתה", "בתוך", "כפיפה", "מצרית", "ונותנה"]
def closing2 : List String := ["הדרן", "עלך", "היה", "מביא"]

theorem chapter2 (n : Nat) :
    (closing2.take 2 = ["הדרן", "עלך"] ∧
     heading closing2 = ["היה", "מביא"] ∧
     heading closing2 = (opening2.drop 1).take 2) ∧
    (chapterAt lengths n = some 2 ↔ 491 < n ∧ n ≤ 650) := by
  exact ⟨by decide, bounds lengths 1 491 650 n (by decide) (by decide)⟩

/-- Sotah 19a:7 through 23b:13. He would take. -/
def opening3 : List String := ["מתני׳", "היה", "נוטל", "את", "מנחתה", "מתוך", "כפיפה", "מצרית", "ונותנה"]
def closing3 : List String := ["הדרן", "עלך", "היה", "נוטל"]

theorem chapter3 (n : Nat) :
    (closing3.take 2 = ["הדרן", "עלך"] ∧
     heading closing3 = ["היה", "נוטל"] ∧
     heading closing3 = (opening3.drop 1).take 2) ∧
    (chapterAt lengths n = some 3 ↔ 650 < n ∧ n ≤ 773) := by
  exact ⟨by decide, bounds lengths 2 650 773 n (by decide) (by decide)⟩

/-- Sotah 23b:14 through 27b:2. A betrothed woman. -/
def opening4 : List String := ["מתני׳", "ארוסה", "ושומרת", "יבם", "לא", "שותות", "ולא", "נוטלות", "כתובה"]
def closing4 : List String := ["הדרן", "עלך", "ארוסה"]

theorem chapter4 (n : Nat) :
    (closing4.take 2 = ["הדרן", "עלך"] ∧
     heading closing4 = ["ארוסה"] ∧
     heading closing4 = (opening4.drop 1).take 1) ∧
    (chapterAt lengths n = some 4 ↔ 773 < n ∧ n ≤ 867) := by
  exact ⟨by decide, bounds lengths 3 773 867 n (by decide) (by decide)⟩

/-- Sotah 27b:3 through 31a:13. Just as the water. -/
def opening5 : List String := ["מתני׳", "כשם", "שהמים", "בודקין", "אותה", "כך", "המים", "בודקין", "אותו"]
def closing5 : List String := ["הדרן", "עלך", "כשם", "שהמים"]

theorem chapter5 (n : Nat) :
    (closing5.take 2 = ["הדרן", "עלך"] ∧
     heading closing5 = ["כשם", "שהמים"] ∧
     heading closing5 = (opening5.drop 1).take 2) ∧
    (chapterAt lengths n = some 5 ↔ 867 < n ∧ n ≤ 987) := by
  exact ⟨by decide, bounds lengths 4 867 987 n (by decide) (by decide)⟩

/-- Sotah 31a:14 through 32a:4. One who warned his wife. -/
def opening6 : List String := ["מתני׳", "מי", "שקינא", "לאשתו", "ונסתרה", "אפילו", "שמע", "מעוף", "הפורח"]
def closing6 : List String := ["הדרן", "עלך", "מי", "שקינא"]

theorem chapter6 (n : Nat) :
    (closing6.take 2 = ["הדרן", "עלך"] ∧
     heading closing6 = ["מי", "שקינא"] ∧
     heading closing6 = (opening6.drop 1).take 2) ∧
    (chapterAt lengths n = some 6 ↔ 987 < n ∧ n ≤ 1018) := by
  exact ⟨by decide, bounds lengths 5 987 1018 n (by decide) (by decide)⟩

/-- Sotah 32a:5 through 42a:7. These are recited. -/
def opening7 : List String := ["מתני׳", "אלו", "נאמרין", "בכל", "לשון", "פרשת", "סוטה", "ווידוי", "מעשר"]
def closing7 : List String := ["הדרן", "עלך", "אלו", "נאמרין"]

theorem chapter7 (n : Nat) :
    (closing7.take 2 = ["הדרן", "עלך"] ∧
     heading closing7 = ["אלו", "נאמרין"] ∧
     heading closing7 = (opening7.drop 1).take 2) ∧
    (chapterAt lengths n = some 7 ↔ 1018 < n ∧ n ≤ 1330) := by
  exact ⟨by decide, bounds lengths 6 1018 1330 n (by decide) (by decide)⟩

/-- Sotah 42a:8 through 44b:9. The priest anointed for war. -/
def opening8 : List String := ["מתני׳", "משוח", "מלחמה", "בשעה", "שמדבר", "אל", "העם", "בלשון", "הקודש"]
def closing8 : List String := ["הדרן", "עלך", "משוח", "מלחמה"]

theorem chapter8 (n : Nat) :
    (closing8.take 2 = ["הדרן", "עלך"] ∧
     heading closing8 = ["משוח", "מלחמה"] ∧
     heading closing8 = (opening8.drop 1).take 2) ∧
    (chapterAt lengths n = some 8 ↔ 1330 < n ∧ n ≤ 1408) := by
  exact ⟨by decide, bounds lengths 7 1330 1408 n (by decide) (by decide)⟩

/-- Sotah 44b:10 through 49b:20. The heifer whose neck is broken. -/
def opening9 : List String := ["מתני׳", "עגלה", "ערופה", "בלשון", "הקודש", "שנאמר", "(דברים", "כא,", "א)"]
def closing9 : List String := ["הדרן", "עלך", "ערופה", "וסליקא", "לן", "מסכת", "סוטה"]

theorem chapter9 (n : Nat) :
    (closing9.take 2 = ["הדרן", "עלך"] ∧
     heading closing9 = ["ערופה"] ∧
     heading closing9 = (opening9.drop 2).take 1 ∧
     closing9.drop 3 = ["וסליקא", "לן", "מסכת", "סוטה"]) ∧
    (chapterAt lengths n = some 9 ↔ 1408 < n ∧ n ≤ 1635) := by
  exact ⟨by decide, bounds lengths 8 1408 1635 n (by decide) (by decide)⟩

end Talmud.ChapterEndingsSotah
