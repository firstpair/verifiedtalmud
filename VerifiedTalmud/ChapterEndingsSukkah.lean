import VerifiedTalmud.ChapterConcordance

/-!
Chapter boundaries in Sukkah, in reading order. The first and last
quotations in each entry come from separate source addresses. Numbering
starts at the first paragraph of this tractate, including each closing.
Only the closing is the subject of the entry. The opening is a witness.
-/
namespace Talmud.ChapterEndingsSukkah
open Catalog ChapterConcordance

def lengths : List Nat := [512, 202, 304, 169, 174]

/-- Sukkah 2a:1 through 20b:9. A sukkah. -/
def opening1 : List String := ["מתני׳", "סוכה", "שהיא", "גבוהה", "למעלה", "מעשרים", "אמה", "פסולה", "ורבי"]
def closing1 : List String := ["הדרן", "עלך", "סוכה"]

theorem chapter1 (n : Nat) :
    (closing1.take 2 = ["הדרן", "עלך"] ∧
     heading closing1 = ["סוכה"] ∧
     heading closing1 = (opening1.drop 1).take 1) ∧
    (chapterAt lengths n = some 1 ↔ 0 < n ∧ n ≤ 512) := by
  exact ⟨by decide, bounds lengths 0 0 512 n (by decide) (by decide)⟩

/-- Sukkah 20b:10 through 29b:3. One who sleeps. -/
def opening2 : List String := ["מתני׳", "הישן", "תחת", "המטה", "בסוכה", "לא", "יצא", "ידי", "חובתו"]
def closing2 : List String := ["הדרן", "עלך", "הישן"]

theorem chapter2 (n : Nat) :
    (closing2.take 2 = ["הדרן", "עלך"] ∧
     heading closing2 = ["הישן"] ∧
     heading closing2 = (opening2.drop 1).take 1) ∧
    (chapterAt lengths n = some 2 ↔ 512 < n ∧ n ≤ 714) := by
  exact ⟨by decide, bounds lengths 1 512 714 n (by decide) (by decide)⟩

/-- Sukkah 29b:4 through 42b:4. A stolen lulav. -/
def opening3 : List String := ["מתני׳", "לולב", "הגזול", "והיבש", "פסול", "של", "אשירה", "ושל", "עיר"]
def closing3 : List String := ["הדרן", "עלך", "לולב", "הגזול"]

theorem chapter3 (n : Nat) :
    (closing3.take 2 = ["הדרן", "עלך"] ∧
     heading closing3 = ["לולב", "הגזול"] ∧
     heading closing3 = (opening3.drop 1).take 2) ∧
    (chapterAt lengths n = some 3 ↔ 714 < n ∧ n ≤ 1018) := by
  exact ⟨by decide, bounds lengths 2 714 1018 n (by decide) (by decide)⟩

/-- Sukkah 42b:5 through 50a:5. The lulav and the willow. -/
def opening4 : List String := ["מתני׳", "לולב", "וערבה", "ששה", "ושבעה", "ההלל", "והשמחה", "שמונה", "סוכה"]
def closing4 : List String := ["הדרן", "עלך", "לולב", "וערבה:"]

theorem chapter4 (n : Nat) :
    (closing4.take 2 = ["הדרן", "עלך"] ∧
     heading closing4 = ["לולב", "וערבה"] ∧
     heading closing4 = (opening4.drop 1).take 2) ∧
    (chapterAt lengths n = some 4 ↔ 1018 < n ∧ n ≤ 1187) := by
  exact ⟨by decide, bounds lengths 3 1018 1187 n (by decide) (by decide)⟩

/-- Sukkah 50a:6 through 56b:9. The flute. -/
def opening5 : List String := ["מתני׳", "החליל", "חמשה", "וששה", "זהו", "החליל", "של", "בית", "השואבה"]
def closing5 : List String := ["הדרן", "עלך", "החליל", "וסליקא", "לה", "מסכת", "סוכה"]

theorem chapter5 (n : Nat) :
    (closing5.take 2 = ["הדרן", "עלך"] ∧
     heading closing5 = ["החליל"] ∧
     heading closing5 = (opening5.drop 1).take 1 ∧
     closing5.drop 3 = ["וסליקא", "לה", "מסכת", "סוכה"]) ∧
    (chapterAt lengths n = some 5 ↔ 1187 < n ∧ n ≤ 1361) := by
  exact ⟨by decide, bounds lengths 4 1187 1361 n (by decide) (by decide)⟩

end Talmud.ChapterEndingsSukkah
