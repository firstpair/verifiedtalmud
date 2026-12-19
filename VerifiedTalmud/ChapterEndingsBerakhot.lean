import VerifiedTalmud.ChapterConcordance

/-!
Chapter boundaries in Berakhot, in reading order. The first and last
quotations in each entry come from separate source addresses. Numbering
starts at the first paragraph of this tractate, including each closing.
Only the closing is the subject of the entry. The opening is a witness.
-/
namespace Talmud.ChapterEndingsBerakhot
open Catalog ChapterConcordance

def lengths : List Nat := [611, 229, 340, 185, 246, 340, 237, 135, 426]

/-- Berakhot 2a:1 through 13a:15. From what time?. -/
def opening1 : List String := ["מתני׳", "מאימתי", "קורין", "את", "שמע", "בערבין.", "משעה", "שהכהנים", "נכנסים"]
def closing1 : List String := ["הדרן", "עלך", "מאימתי"]

theorem chapter1 (n : Nat) :
    (closing1.take 2 = ["הדרן", "עלך"] ∧
     heading closing1 = ["מאימתי"] ∧
     heading closing1 = (opening1.drop 1).take 1) ∧
    (chapterAt lengths n = some 1 ↔ 0 < n ∧ n ≤ 611) := by
  exact ⟨by decide, bounds lengths 0 0 611 n (by decide) (by decide)⟩

/-- Berakhot 13a:16 through 17b:11. One who was reading. -/
def opening2 : List String := ["מתני׳", "היה", "קורא", "בתורה", "והגיע", "זמן", "המקרא", "אם", "כוון"]
def closing2 : List String := ["הדרן", "עלך", "היה", "קורא"]

theorem chapter2 (n : Nat) :
    (closing2.take 2 = ["הדרן", "עלך"] ∧
     heading closing2 = ["היה", "קורא"] ∧
     heading closing2 = (opening2.drop 1).take 2) ∧
    (chapterAt lengths n = some 2 ↔ 611 < n ∧ n ≤ 840) := by
  exact ⟨by decide, bounds lengths 1 611 840 n (by decide) (by decide)⟩

/-- Berakhot 17b:12 through 26a:10. One whose relative has died. -/
def opening3 : List String := ["מתני׳", "מי", "שמתו", "מוטל", "לפניו", "פטור", "מק\"ש", "ומן", "התפלה"]
def closing3 : List String := ["הדרן", "עלך", "מי", "שמתו"]

theorem chapter3 (n : Nat) :
    (closing3.take 2 = ["הדרן", "עלך"] ∧
     heading closing3 = ["מי", "שמתו"] ∧
     heading closing3 = (opening3.drop 1).take 2) ∧
    (chapterAt lengths n = some 3 ↔ 840 < n ∧ n ≤ 1180) := by
  exact ⟨by decide, bounds lengths 2 840 1180 n (by decide) (by decide)⟩

/-- Berakhot 26a:11 through 30b:13. The morning prayer. -/
def opening4 : List String := ["מתני׳", "תפלת", "השחר", "עד", "חצות", "ר'", "יהודה", "אומר", "עד"]
def closing4 : List String := ["הדרן", "עלך", "תפלת", "השחר"]

theorem chapter4 (n : Nat) :
    (closing4.take 2 = ["הדרן", "עלך"] ∧
     heading closing4 = ["תפלת", "השחר"] ∧
     heading closing4 = (opening4.drop 1).take 2) ∧
    (chapterAt lengths n = some 4 ↔ 1180 < n ∧ n ≤ 1365) := by
  exact ⟨by decide, bounds lengths 3 1180 1365 n (by decide) (by decide)⟩

/-- Berakhot 30b:14 through 34b:32. One does not stand to pray. -/
def opening5 : List String := ["מתני׳", "אין", "עומדין", "להתפלל", "אלא", "מתוך", "כובד", "ראש", "חסידים"]
def closing5 : List String := ["הדרן", "עלך", "אין", "עומדין"]

theorem chapter5 (n : Nat) :
    (closing5.take 2 = ["הדרן", "עלך"] ∧
     heading closing5 = ["אין", "עומדין"] ∧
     heading closing5 = (opening5.drop 1).take 2) ∧
    (chapterAt lengths n = some 5 ↔ 1365 < n ∧ n ≤ 1611) := by
  exact ⟨by decide, bounds lengths 4 1365 1611 n (by decide) (by decide)⟩

/-- Berakhot 35a:1 through 45a:3. How does one bless?. -/
def opening6 : List String := ["מתני׳", "כיצד", "מברכין", "על", "הפירות", "על", "פירות", "האילן", "הוא"]
def closing6 : List String := ["הדרן", "עלך", "כיצד", "מברכין"]

theorem chapter6 (n : Nat) :
    (closing6.take 2 = ["הדרן", "עלך"] ∧
     heading closing6 = ["כיצד", "מברכין"] ∧
     heading closing6 = (opening6.drop 1).take 2) ∧
    (chapterAt lengths n = some 6 ↔ 1611 < n ∧ n ≤ 1951) := by
  exact ⟨by decide, bounds lengths 5 1611 1951 n (by decide) (by decide)⟩

/-- Berakhot 45a:4 through 51b:10. Three who ate together. -/
def opening7 : List String := ["מתני׳", "שלשה", "שאכלו", "כאחת", "חייבין", "לזמן", "אכל", "דמאי", "ומעשר"]
def closing7 : List String := ["הדרן", "עלך", "שלשה", "שאכלו"]

theorem chapter7 (n : Nat) :
    (closing7.take 2 = ["הדרן", "עלך"] ∧
     heading closing7 = ["שלשה", "שאכלו"] ∧
     heading closing7 = (opening7.drop 1).take 2) ∧
    (chapterAt lengths n = some 7 ↔ 1951 < n ∧ n ≤ 2188) := by
  exact ⟨by decide, bounds lengths 6 1951 2188 n (by decide) (by decide)⟩

/-- Berakhot 51b:11 through 53b:33. These matters. -/
def opening8 : List String := ["מתני׳", "אלו", "דברים", "שבין", "בית", "שמאי", "ובין", "בית", "הלל"]
def closing8 : List String := ["הדרן", "עלך", "אלו", "דברים"]

theorem chapter8 (n : Nat) :
    (closing8.take 2 = ["הדרן", "עלך"] ∧
     heading closing8 = ["אלו", "דברים"] ∧
     heading closing8 = (opening8.drop 1).take 2) ∧
    (chapterAt lengths n = some 8 ↔ 2188 < n ∧ n ≤ 2323) := by
  exact ⟨by decide, bounds lengths 7 2188 2323 n (by decide) (by decide)⟩

/-- Berakhot 54a:1 through 64a:15. One who sees. -/
def opening9 : List String := ["מתני׳", "הרואה", "מקום", "שנעשו", "בו", "נסים", "לישראל", "אומר", "ברוך"]
def closing9 : List String := ["הדרן", "עלך", "הרואה", "וסליקא", "לה", "מסכת", "ברכות"]

theorem chapter9 (n : Nat) :
    (closing9.take 2 = ["הדרן", "עלך"] ∧
     heading closing9 = ["הרואה"] ∧
     heading closing9 = (opening9.drop 1).take 1 ∧
     closing9.drop 3 = ["וסליקא", "לה", "מסכת", "ברכות"]) ∧
    (chapterAt lengths n = some 9 ↔ 2323 < n ∧ n ≤ 2749) := by
  exact ⟨by decide, bounds lengths 8 2323 2749 n (by decide) (by decide)⟩

end Talmud.ChapterEndingsBerakhot
