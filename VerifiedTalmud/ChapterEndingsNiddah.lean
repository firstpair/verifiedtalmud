import VerifiedTalmud.ChapterConcordance

/-!
Chapter boundaries in Niddah, in reading order. The first and last
quotations in each entry come from separate source addresses. Numbering
starts at the first paragraph of this tractate, including each closing.
Only the closing is the subject of the entry. The opening is a witness.
-/
namespace Talmud.ChapterEndingsNiddah
open Catalog ChapterConcordance

def lengths : List Nat := [343, 328, 442, 304, 321, 237, 114, 82, 187, 307]

/-- Niddah 2a:1 through 12b:11. Shammai says. -/
def opening1 : List String := ["מתני׳", "שמאי", "אומר", "כל", "הנשים", "דיין", "שעתן", "הלל", "אומר"]
def closing1 : List String := ["הדרן", "עלך", "שמאי", "אומר"]

theorem chapter1 (n : Nat) :
    (closing1.take 2 = ["הדרן", "עלך"] ∧
     heading closing1 = ["שמאי", "אומר"] ∧
     heading closing1 = (opening1.drop 1).take 2 ∧
     (heading closing1 |>.drop 0).take 1 = nameForm «shammai») ∧
    (chapterAt lengths n = some 1 ↔ 0 < n ∧ n ≤ 343) := by
  exact ⟨by decide, bounds lengths 0 0 343 n (by decide) (by decide)⟩

/-- Niddah 13a:1 through 21a:3. Every hand. -/
def opening2 : List String := ["מתני׳", "כל", "היד", "המרבה", "לבדוק", "בנשים", "משובחת", "ובאנשים", "תקצץ"]
def closing2 : List String := ["הדרן", "עלך", "כל", "היד"]

theorem chapter2 (n : Nat) :
    (closing2.take 2 = ["הדרן", "עלך"] ∧
     heading closing2 = ["כל", "היד"] ∧
     heading closing2 = (opening2.drop 1).take 2) ∧
    (chapterAt lengths n = some 2 ↔ 343 < n ∧ n ≤ 671) := by
  exact ⟨by decide, bounds lengths 1 343 671 n (by decide) (by decide)⟩

/-- Niddah 21a:4 through 31b:17. One who miscarries a piece of tissue. -/
def opening3 : List String := ["מתני׳", "המפלת", "חתיכה", "אם", "יש", "עמה", "דם", "טמאה", "ואם"]
def closing3 : List String := ["הדרן", "עלך", "המפלת", "חתיכה"]

theorem chapter3 (n : Nat) :
    (closing3.take 2 = ["הדרן", "עלך"] ∧
     heading closing3 = ["המפלת", "חתיכה"] ∧
     heading closing3 = (opening3.drop 1).take 2) ∧
    (chapterAt lengths n = some 3 ↔ 671 < n ∧ n ≤ 1113) := by
  exact ⟨by decide, bounds lengths 2 671 1113 n (by decide) (by decide)⟩

/-- Niddah 31b:18 through 39b:12. Daughters of the Kutim. -/
def opening4 : List String := ["מתני׳", "בנות", "כותים", "נדות", "מעריסתן", "והכותים", "מטמאים", "משכב", "תחתון"]
def closing4 : List String := ["הדרן", "עלך", "בנות", "כותים"]

theorem chapter4 (n : Nat) :
    (closing4.take 2 = ["הדרן", "עלך"] ∧
     heading closing4 = ["בנות", "כותים"] ∧
     heading closing4 = (opening4.drop 1).take 2) ∧
    (chapterAt lengths n = some 4 ↔ 1113 < n ∧ n ≤ 1417) := by
  exact ⟨by decide, bounds lengths 3 1113 1417 n (by decide) (by decide)⟩

/-- Niddah 40a:1 through 48a:10. Birth through the abdominal wall. -/
def opening5 : List String := ["מתני׳", "יוצא", "דופן", "אין", "יושבין", "עליו", "ימי", "טומאה", "וימי"]
def closing5 : List String := ["הדרן", "עלך", "יוצא", "דופן"]

theorem chapter5 (n : Nat) :
    (closing5.take 2 = ["הדרן", "עלך"] ∧
     heading closing5 = ["יוצא", "דופן"] ∧
     heading closing5 = (opening5.drop 1).take 2) ∧
    (chapterAt lengths n = some 5 ↔ 1417 < n ∧ n ≤ 1738) := by
  exact ⟨by decide, bounds lengths 4 1417 1738 n (by decide) (by decide)⟩

/-- Niddah 48a:11 through 54b:9. A sign appeared. -/
def opening6 : List String := ["מתני׳", "בא", "סימן", "התחתון", "עד", "שלא", "בא", "העליון", "או"]
def closing6 : List String := ["הדרן", "עלך", "בא", "סימן"]

theorem chapter6 (n : Nat) :
    (closing6.take 2 = ["הדרן", "עלך"] ∧
     heading closing6 = ["בא", "סימן"] ∧
     heading closing6 = (opening6.drop 1).take 2) ∧
    (chapterAt lengths n = some 6 ↔ 1738 < n ∧ n ≤ 1975) := by
  exact ⟨by decide, bounds lengths 5 1738 1975 n (by decide) (by decide)⟩

/-- Niddah 54b:10 through 57a:17. Menstrual blood. -/
def opening7 : List String := ["מתני׳", "דם", "הנדה", "ובשר", "המת", "מטמאין", "לחין", "ומטמאין", "יבשין"]
def closing7 : List String := ["הדרן", "עלך", "דם", "הנדה"]

theorem chapter7 (n : Nat) :
    (closing7.take 2 = ["הדרן", "עלך"] ∧
     heading closing7 = ["דם", "הנדה"] ∧
     heading closing7 = (opening7.drop 1).take 2) ∧
    (chapterAt lengths n = some 7 ↔ 1975 < n ∧ n ≤ 2089) := by
  exact ⟨by decide, bounds lengths 6 1975 2089 n (by decide) (by decide)⟩

/-- Niddah 57b:1 through 59a:17. One who sees a stain. -/
def opening8 : List String := ["מתני׳", "הרואה", "כתם", "על", "בשרה", "כנגד", "בית", "התורפה", "טמאה"]
def closing8 : List String := ["הדרן", "עלך", "הרואה", "כתם"]

theorem chapter8 (n : Nat) :
    (closing8.take 2 = ["הדרן", "עלך"] ∧
     heading closing8 = ["הרואה", "כתם"] ∧
     heading closing8 = (opening8.drop 1).take 2) ∧
    (chapterAt lengths n = some 8 ↔ 2089 < n ∧ n ≤ 2171) := by
  exact ⟨by decide, bounds lengths 7 2089 2171 n (by decide) (by decide)⟩

/-- Niddah 59b:1 through 64b:4. The woman. -/
def opening9 : List String := ["מתני׳", "האשה", "שהיא", "עושה", "צרכיה", "וראתה", "דם", "רבי", "מאיר"]
def closing9 : List String := ["הדרן", "עלך", "האשה"]

theorem chapter9 (n : Nat) :
    (closing9.take 2 = ["הדרן", "עלך"] ∧
     heading closing9 = ["האשה"] ∧
     heading closing9 = (opening9.drop 1).take 1) ∧
    (chapterAt lengths n = some 9 ↔ 2171 < n ∧ n ≤ 2358) := by
  exact ⟨by decide, bounds lengths 8 2171 2358 n (by decide) (by decide)⟩

/-- Niddah 64b:5 through 73a:16. A young girl. -/
def opening10 : List String := ["מתני׳", "תינוקת", "שלא", "הגיע", "זמנה", "לראות", "וניסת", "ב\"ש", "אומרים"]
def closing10 : List String := ["הדרן", "עלך", "תינוקת", "וסליקא", "לה", "מסכת", "נדה"]

theorem chapter10 (n : Nat) :
    (closing10.take 2 = ["הדרן", "עלך"] ∧
     heading closing10 = ["תינוקת"] ∧
     heading closing10 = (opening10.drop 1).take 1 ∧
     closing10.drop 3 = ["וסליקא", "לה", "מסכת", "נדה"]) ∧
    (chapterAt lengths n = some 10 ↔ 2358 < n ∧ n ≤ 2665) := by
  exact ⟨by decide, bounds lengths 9 2358 2665 n (by decide) (by decide)⟩

end Talmud.ChapterEndingsNiddah
