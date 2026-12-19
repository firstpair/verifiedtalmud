import VerifiedTalmud.ChapterConcordance

/-!
Chapter boundaries in Makkot, in reading order. The first and last
quotations in each entry come from separate source addresses. Numbering
starts at the first paragraph of this tractate, including each closing.
Only the closing is the subject of the entry. The opening is a witness.
-/
namespace Talmud.ChapterEndingsMakkot
open Catalog ChapterConcordance

def lengths : List Nat := [158, 205, 346]

/-- Makkot 2a:1 through 7a:13. How are the witnesses punished?. -/
def opening1 : List String := ["מתני׳", "כיצד", "העדים", "נעשים", "זוממין", "מעידין", "אנו", "באיש", "פלוני"]
def closing1 : List String := ["הדרן", "עלך", "כיצד", "העדים"]

theorem chapter1 (n : Nat) :
    (closing1.take 2 = ["הדרן", "עלך"] ∧
     heading closing1 = ["כיצד", "העדים"] ∧
     heading closing1 = (opening1.drop 1).take 2) ∧
    (chapterAt lengths n = some 1 ↔ 0 < n ∧ n ≤ 158) := by
  exact ⟨by decide, bounds lengths 0 0 158 n (by decide) (by decide)⟩

/-- Makkot 7a:14 through 13a:7. Those who go into exile. -/
def opening2 : List String := ["מתני׳", "אלו", "הן", "הגולין", "ההורג", "נפש", "בשגגה", "היה", "מעגל"]
def closing2 : List String := ["הדרן", "עלך", "אלו", "הן", "הגולין"]

theorem chapter2 (n : Nat) :
    (closing2.take 2 = ["הדרן", "עלך"] ∧
     heading closing2 = ["אלו", "הן", "הגולין"] ∧
     heading closing2 = (opening2.drop 1).take 3) ∧
    (chapterAt lengths n = some 2 ↔ 158 < n ∧ n ≤ 363) := by
  exact ⟨by decide, bounds lengths 1 158 363 n (by decide) (by decide)⟩

/-- Makkot 13a:8 through 24b:5. Those who receive lashes. -/
def opening3 : List String := ["מתני׳", "ואלו", "הן", "הלוקין", "הבא", "על", "אחותו", "ועל", "אחות"]
def closing3 : List String := ["הדרן", "עלך", "אלו", "הן", "הלוקין", "וסליקא", "לה", "מסכת", "מכות"]

theorem chapter3 (n : Nat) :
    (closing3.take 2 = ["הדרן", "עלך"] ∧
     heading closing3 = ["אלו", "הן", "הלוקין"] ∧
     (opening3.drop 1).take 3 = ["ואלו", "הן", "הלוקין"] ∧
     heading closing3 ≠ (opening3.drop 1).take 3 ∧
     closing3.drop 5 = ["וסליקא", "לה", "מסכת", "מכות"]) ∧
    (chapterAt lengths n = some 3 ↔ 363 < n ∧ n ≤ 709) := by
  exact ⟨by decide, bounds lengths 2 363 709 n (by decide) (by decide)⟩

end Talmud.ChapterEndingsMakkot
