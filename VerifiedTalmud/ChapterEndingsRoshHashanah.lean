import VerifiedTalmud.ChapterConcordance

/-!
Chapter boundaries in Rosh Hashanah, in reading order. The first and last
quotations in each entry come from separate source addresses. Numbering
starts at the first paragraph of this tractate, including each closing.
Only the closing is the subject of the entry. The opening is a witness.
-/
namespace Talmud.ChapterEndingsRoshHashanah
open Catalog ChapterConcordance

def lengths : List Nat := [565, 102, 146, 212]

/-- Rosh Hashanah 2a:1 through 22a:12. Four new years. -/
def opening1 : List String := ["מתני׳", "ארבעה", "ראשי", "שנים", "הם", "באחד", "בניסן", "ר\"ה", "למלכים"]
def closing1 : List String := ["הדרן", "עלך", "ארבעה", "ראשי", "שנים"]

theorem chapter1 (n : Nat) :
    (closing1.take 2 = ["הדרן", "עלך"] ∧
     heading closing1 = ["ארבעה", "ראשי", "שנים"] ∧
     heading closing1 = (opening1.drop 1).take 3) ∧
    (chapterAt lengths n = some 1 ↔ 0 < n ∧ n ≤ 565) := by
  exact ⟨by decide, bounds lengths 0 0 565 n (by decide) (by decide)⟩

/-- Rosh Hashanah 22a:13 through 25b:6. If they do not recognize them. -/
def opening2 : List String := ["מתני׳", "אם", "אינן", "מכירין", "אותו", "משלחין", "עמו", "אחר", "להעידו"]
def closing2 : List String := ["הדרן", "עלך", "אם", "אינן", "מכירין"]

theorem chapter2 (n : Nat) :
    (closing2.take 2 = ["הדרן", "עלך"] ∧
     heading closing2 = ["אם", "אינן", "מכירין"] ∧
     heading closing2 = (opening2.drop 1).take 3) ∧
    (chapterAt lengths n = some 2 ↔ 565 < n ∧ n ≤ 667) := by
  exact ⟨by decide, bounds lengths 1 565 667 n (by decide) (by decide)⟩

/-- Rosh Hashanah 25b:7 through 29b:4. The court saw it. -/
def opening3 : List String := ["מתני׳", "ראוהו", "בית", "דין", "וכל", "ישראל", "נחקרו", "העדים", "ולא"]
def closing3 : List String := ["הדרן", "עלך", "ראוהו", "בית", "דין"]

theorem chapter3 (n : Nat) :
    (closing3.take 2 = ["הדרן", "עלך"] ∧
     heading closing3 = ["ראוהו", "בית", "דין"] ∧
     heading closing3 = (opening3.drop 1).take 3) ∧
    (chapterAt lengths n = some 3 ↔ 667 < n ∧ n ≤ 813) := by
  exact ⟨by decide, bounds lengths 2 667 813 n (by decide) (by decide)⟩

/-- Rosh Hashanah 29b:5 through 35a:13. A festival. -/
def opening4 : List String := ["מתני׳", "יום", "טוב", "של", "ר\"ה", "שחל", "להיות", "בשבת", "במקדש"]
def closing4 : List String := ["הדרן", "עלך", "יום", "טוב", "וסליקא", "לה", "מסכת", "ראש", "השנה"]

theorem chapter4 (n : Nat) :
    (closing4.take 2 = ["הדרן", "עלך"] ∧
     heading closing4 = ["יום", "טוב"] ∧
     heading closing4 = (opening4.drop 1).take 2 ∧
     closing4.drop 4 = ["וסליקא", "לה", "מסכת", "ראש", "השנה"]) ∧
    (chapterAt lengths n = some 4 ↔ 813 < n ∧ n ≤ 1025) := by
  exact ⟨by decide, bounds lengths 3 813 1025 n (by decide) (by decide)⟩

end Talmud.ChapterEndingsRoshHashanah
