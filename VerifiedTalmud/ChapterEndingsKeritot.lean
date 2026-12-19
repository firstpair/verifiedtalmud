import VerifiedTalmud.ChapterConcordance

/-!
Chapter boundaries in Keritot, in reading order. The first and last
quotations in each entry come from separate source addresses. Numbering
starts at the first paragraph of this tractate, including each closing.
Only the closing is the subject of the entry. The opening is a witness.
-/
namespace Talmud.ChapterEndingsKeritot
open Catalog ChapterConcordance

def lengths : List Nat := [350, 138, 247, 123, 125, 228]

/-- Keritot 2a:1 through 8b:3. Thirty-six transgressions. -/
def opening1 : List String := ["מתני׳", "שלשים", "ושש", "כריתות", "בתורה", "הבא", "על", "האם", "ועל"]
def closing1 : List String := ["הדרן", "עלך", "שלשים", "ושש"]

theorem chapter1 (n : Nat) :
    (closing1.take 2 = ["הדרן", "עלך"] ∧
     heading closing1 = ["שלשים", "ושש"] ∧
     heading closing1 = (opening1.drop 1).take 2) ∧
    (chapterAt lengths n = some 1 ↔ 0 < n ∧ n ≤ 350) := by
  exact ⟨by decide, bounds lengths 0 0 350 n (by decide) (by decide)⟩

/-- Keritot 8b:4 through 11b:5. Four who lack atonement. -/
def opening2 : List String := ["מתני׳", "ארבעה", "מחוסרי", "כפרה", "וארבעה", "מביאין", "על", "הזדון", "כשוגג"]
def closing2 : List String := ["הדרן", "עלך", "ארבעה", "מחוסרי", "כפרה"]

theorem chapter2 (n : Nat) :
    (closing2.take 2 = ["הדרן", "עלך"] ∧
     heading closing2 = ["ארבעה", "מחוסרי", "כפרה"] ∧
     heading closing2 = (opening2.drop 1).take 3) ∧
    (chapterAt lengths n = some 2 ↔ 350 < n ∧ n ≤ 488) := by
  exact ⟨by decide, bounds lengths 1 350 488 n (by decide) (by decide)⟩

/-- Keritot 11b:6 through 17a:25. They told him. -/
def opening3 : List String := ["מתני׳", "אמרו", "לו", "אכלת", "חלב", "מביא", "חטאת", "עד", "אומר"]
def closing3 : List String := ["הדרן", "עלך", "אמרו", "לו"]

theorem chapter3 (n : Nat) :
    (closing3.take 2 = ["הדרן", "עלך"] ∧
     heading closing3 = ["אמרו", "לו"] ∧
     heading closing3 = (opening3.drop 1).take 2) ∧
    (chapterAt lengths n = some 3 ↔ 488 < n ∧ n ≤ 735) := by
  exact ⟨by decide, bounds lengths 2 488 735 n (by decide) (by decide)⟩

/-- Keritot 17a:26 through 20b:6. Doubt about eating forbidden fat. -/
def opening4 : List String := ["מתני׳", "ספק", "אכל", "חלב", "ספק", "לא", "אכל", "ואפילו", "אכל"]
def closing4 : List String := ["הדרן", "עלך", "ספק", "אכל", "חלב"]

theorem chapter4 (n : Nat) :
    (closing4.take 2 = ["הדרן", "עלך"] ∧
     heading closing4 = ["ספק", "אכל", "חלב"] ∧
     heading closing4 = (opening4.drop 1).take 3) ∧
    (chapterAt lengths n = some 4 ↔ 735 < n ∧ n ≤ 858) := by
  exact ⟨by decide, bounds lengths 3 735 858 n (by decide) (by decide)⟩

/-- Keritot 20b:7 through 23b:11. Blood of slaughter. -/
def opening5 : List String := ["מתני׳", "אכל", "דם", "שחיטה", "בבהמה", "בחיה", "ובעוף", "בין", "טמאין"]
def closing5 : List String := ["הדרן", "עלך", "דם", "שחיטה"]

theorem chapter5 (n : Nat) :
    (closing5.take 2 = ["הדרן", "עלך"] ∧
     heading closing5 = ["דם", "שחיטה"] ∧
     heading closing5 = (opening5.drop 2).take 2) ∧
    (chapterAt lengths n = some 5 ↔ 858 < n ∧ n ≤ 983) := by
  exact ⟨by decide, bounds lengths 4 858 983 n (by decide) (by decide)⟩

/-- Keritot 23b:12 through 28b:9. One who brings a guilt offering. -/
def opening6 : List String := ["מתני׳", "המביא", "אשם", "תלוי", "ונודע", "לו", "שלא", "חטא", "אם"]
def closing6 : List String := ["הדרן", "עלך", "המביא", "אשם", "וסליקא", "לה", "מסכת", "כריתות"]

theorem chapter6 (n : Nat) :
    (closing6.take 2 = ["הדרן", "עלך"] ∧
     heading closing6 = ["המביא", "אשם"] ∧
     heading closing6 = (opening6.drop 1).take 2 ∧
     closing6.drop 4 = ["וסליקא", "לה", "מסכת", "כריתות"]) ∧
    (chapterAt lengths n = some 6 ↔ 983 < n ∧ n ≤ 1211) := by
  exact ⟨by decide, bounds lengths 5 983 1211 n (by decide) (by decide)⟩

end Talmud.ChapterEndingsKeritot
