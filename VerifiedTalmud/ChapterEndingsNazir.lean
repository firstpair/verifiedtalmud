import VerifiedTalmud.ChapterConcordance

/-!
Chapter boundaries in Nazir, in reading order. The first and last
quotations in each entry come from separate source addresses. Numbering
starts at the first paragraph of this tractate, including each closing.
Only the closing is the subject of the entry. The opening is a witness.
-/
namespace Talmud.ChapterEndingsNazir
open Catalog ChapterConcordance

def lengths : List Nat := [172, 120, 80, 205, 59, 269, 185, 80, 129]

/-- Nazir 2a:1 through 8b:12. All substitute formulas. -/
def opening1 : List String := ["מתני׳", "כל", "כינויי", "נזירות", "כנזירות"]
def closing1 : List String := ["הדרן", "עלך", "כל", "כנויי"]

theorem chapter1 (n : Nat) :
    (closing1.take 2 = ["הדרן", "עלך"] ∧
     heading closing1 = ["כל", "כנויי"] ∧
     (opening1.drop 1).take 2 = ["כל", "כינויי"] ∧
     heading closing1 ≠ (opening1.drop 1).take 2) ∧
    (chapterAt lengths n = some 1 ↔ 0 < n ∧ n ≤ 172) := by
  exact ⟨by decide, bounds lengths 0 0 172 n (by decide) (by decide)⟩

/-- Nazir 9a:1 through 16a:3. I am a nazirite. -/
def opening2 : List String := ["מתני׳", "הריני", "נזיר", "מן", "הגרוגרות", "ומן", "הדבילה", "בש\"א", "נזיר"]
def closing2 : List String := ["הדרן", "עלך", "הריני", "נזיר"]

theorem chapter2 (n : Nat) :
    (closing2.take 2 = ["הדרן", "עלך"] ∧
     heading closing2 = ["הריני", "נזיר"] ∧
     heading closing2 = (opening2.drop 1).take 2) ∧
    (chapterAt lengths n = some 2 ↔ 172 < n ∧ n ≤ 292) := by
  exact ⟨by decide, bounds lengths 1 172 292 n (by decide) (by decide)⟩

/-- Nazir 16a:4 through 20b:2. One who said. -/
def opening3 : List String := ["מתני׳", "מי", "שאמר", "הריני", "נזיר", "מגלח", "יום", "שלשים", "ואחד"]
def closing3 : List String := ["הדרן", "עלך", "מי", "שאמר"]

theorem chapter3 (n : Nat) :
    (closing3.take 2 = ["הדרן", "עלך"] ∧
     heading closing3 = ["מי", "שאמר"] ∧
     heading closing3 = (opening3.drop 1).take 2) ∧
    (chapterAt lengths n = some 3 ↔ 292 < n ∧ n ≤ 372) := by
  exact ⟨by decide, bounds lengths 2 292 372 n (by decide) (by decide)⟩

/-- Nazir 20b:3 through 30b:10. One who said. -/
def opening4 : List String := ["מתני׳", "מי", "שאמר", "הריני", "נזיר", "ושמע", "חבירו", "ואמר", "ואני"]
def closing4 : List String := ["הדרן", "עלך", "מי", "שאמר"]

theorem chapter4 (n : Nat) :
    (closing4.take 2 = ["הדרן", "עלך"] ∧
     heading closing4 = ["מי", "שאמר"] ∧
     heading closing4 = (opening4.drop 1).take 2) ∧
    (chapterAt lengths n = some 4 ↔ 372 < n ∧ n ≤ 577) := by
  exact ⟨by decide, bounds lengths 3 372 577 n (by decide) (by decide)⟩

/-- Nazir 30b:11 through 34a:9. The school of Shammai. -/
def opening5 : List String := ["מתני׳", "בית", "שמאי", "אומרים", "הקדש", "טעות", "הקדש"]
def closing5 : List String := ["הדרן", "עלך", "בית", "שמאי"]

theorem chapter5 (n : Nat) :
    (closing5.take 2 = ["הדרן", "עלך"] ∧
     heading closing5 = ["בית", "שמאי"] ∧
     heading closing5 = (opening5.drop 1).take 2) ∧
    (chapterAt lengths n = some 5 ↔ 577 < n ∧ n ≤ 636) := by
  exact ⟨by decide, bounds lengths 4 577 636 n (by decide) (by decide)⟩

/-- Nazir 34a:10 through 47a:5. Three kinds. -/
def opening6 : List String := ["מתני׳", "שלשה", "מינין", "אסורין", "בנזיר", "הטומאה", "והתגלחת", "והיוצא", "מן"]
def closing6 : List String := ["הדרן", "עלך", "שלשה", "מינין"]

theorem chapter6 (n : Nat) :
    (closing6.take 2 = ["הדרן", "עלך"] ∧
     heading closing6 = ["שלשה", "מינין"] ∧
     heading closing6 = (opening6.drop 1).take 2) ∧
    (chapterAt lengths n = some 6 ↔ 636 < n ∧ n ≤ 905) := by
  exact ⟨by decide, bounds lengths 5 636 905 n (by decide) (by decide)⟩

/-- Nazir 47a:6 through 57a:3. The high priest. -/
def opening7 : List String := ["מתני׳", "כהן", "גדול", "ונזיר", "אין", "מיטמאין", "לקרוביהן", "אבל", "מיטמאין"]
def closing7 : List String := ["הדרן", "עלך", "כהן", "גדול"]

theorem chapter7 (n : Nat) :
    (closing7.take 2 = ["הדרן", "עלך"] ∧
     heading closing7 = ["כהן", "גדול"] ∧
     heading closing7 = (opening7.drop 1).take 2) ∧
    (chapterAt lengths n = some 7 ↔ 905 < n ∧ n ≤ 1090) := by
  exact ⟨by decide, bounds lengths 6 905 1090 n (by decide) (by decide)⟩

/-- Nazir 57a:4 through 61a:5. Two nazirites. -/
def opening8 : List String := ["מתני׳", "שני", "נזירים", "שאמר", "להן", "אחד", "ראיתי", "אחד", "מכם"]
def closing8 : List String := ["הדרן", "עלך", "שני", "נזירים"]

theorem chapter8 (n : Nat) :
    (closing8.take 2 = ["הדרן", "עלך"] ∧
     heading closing8 = ["שני", "נזירים"] ∧
     heading closing8 = (opening8.drop 1).take 2) ∧
    (chapterAt lengths n = some 8 ↔ 1090 < n ∧ n ≤ 1170) := by
  exact ⟨by decide, bounds lengths 7 1090 1170 n (by decide) (by decide)⟩

/-- Nazir 61a:6 through 66b:5. The Kutim have no naziriteship. -/
def opening9 : List String := ["מתני׳", "הכותים", "אין", "להם", "נזירות", "נשים", "ועבדים", "יש", "להן"]
def closing9 : List String := ["הדרן", "עלך", "הכותים", "אין", "להם", "נזירות", "וסליקא", "לה", "מסכת", "נזיר"]

theorem chapter9 (n : Nat) :
    (closing9.take 2 = ["הדרן", "עלך"] ∧
     heading closing9 = ["הכותים", "אין", "להם", "נזירות"] ∧
     heading closing9 = (opening9.drop 1).take 4 ∧
     closing9.drop 6 = ["וסליקא", "לה", "מסכת", "נזיר"]) ∧
    (chapterAt lengths n = some 9 ↔ 1170 < n ∧ n ≤ 1299) := by
  exact ⟨by decide, bounds lengths 8 1170 1299 n (by decide) (by decide)⟩

end Talmud.ChapterEndingsNazir
