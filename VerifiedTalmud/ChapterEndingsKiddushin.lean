import VerifiedTalmud.ChapterConcordance

/-!
Chapter boundaries in Kiddushin, in reading order. The first and last
quotations in each entry come from separate source addresses. Numbering
starts at the first paragraph of this tractate, including each closing.
Only the closing is the subject of the entry. The opening is a witness.
-/
namespace Talmud.ChapterEndingsKiddushin
open Catalog ChapterConcordance

def lengths : List Nat := [1199, 471, 324, 412]

/-- Kiddushin 2a:1 through 41a:2. A woman is betrothed. -/
def opening1 : List String := ["מתני׳", "האשה", "נקנית", "בשלוש", "דרכים", "וקונה", "את", "עצמה", "בשתי"]
def closing1 : List String := ["הדרן", "עלך", "האשה", "נקנית"]

theorem chapter1 (n : Nat) :
    (closing1.take 2 = ["הדרן", "עלך"] ∧
     heading closing1 = ["האשה", "נקנית"] ∧
     heading closing1 = (opening1.drop 1).take 2) ∧
    (chapterAt lengths n = some 1 ↔ 0 < n ∧ n ≤ 1199) := by
  exact ⟨by decide, bounds lengths 0 0 1199 n (by decide) (by decide)⟩

/-- Kiddushin 41a:3 through 58b:11. A man betroths. -/
def opening2 : List String := ["מתני׳", "האיש", "מקדש", "בו", "ובשלוחו", "האשה", "מתקדשת", "בה", "ובשלוחה"]
def closing2 : List String := ["הדרן", "עלך", "האיש", "מקדש"]

theorem chapter2 (n : Nat) :
    (closing2.take 2 = ["הדרן", "עלך"] ∧
     heading closing2 = ["האיש", "מקדש"] ∧
     heading closing2 = (opening2.drop 1).take 2) ∧
    (chapterAt lengths n = some 2 ↔ 1199 < n ∧ n ≤ 1670) := by
  exact ⟨by decide, bounds lengths 1 1199 1670 n (by decide) (by decide)⟩

/-- Kiddushin 58b:12 through 69a:11. One who says. -/
def opening3 : List String := ["מתני׳", "האומר", "לחבירו", "צא", "וקדש", "לי", "אשה", "פלונית", "והלך"]
def closing3 : List String := ["הדרן", "עלך", "האומר"]

theorem chapter3 (n : Nat) :
    (closing3.take 2 = ["הדרן", "עלך"] ∧
     heading closing3 = ["האומר"] ∧
     heading closing3 = (opening3.drop 1).take 1) ∧
    (chapterAt lengths n = some 3 ↔ 1670 < n ∧ n ≤ 1994) := by
  exact ⟨by decide, bounds lengths 2 1670 1994 n (by decide) (by decide)⟩

/-- Kiddushin 69a:12 through 82b:6. Ten lineages. -/
def opening4 : List String := ["מתני׳", "עשרה", "יוחסים", "עלו", "מבבל", "כהני", "לויי", "ישראלי", "חללי"]
def closing4 : List String := ["הדרן", "עלך", "עשרה", "יוחסין", "וסליקא", "מסכת", "קידושין"]

theorem chapter4 (n : Nat) :
    (closing4.take 2 = ["הדרן", "עלך"] ∧
     heading closing4 = ["עשרה", "יוחסין"] ∧
     (opening4.drop 1).take 2 = ["עשרה", "יוחסים"] ∧
     heading closing4 ≠ (opening4.drop 1).take 2 ∧
     closing4.drop 4 = ["וסליקא", "מסכת", "קידושין"]) ∧
    (chapterAt lengths n = some 4 ↔ 1994 < n ∧ n ≤ 2406) := by
  exact ⟨by decide, bounds lengths 3 1994 2406 n (by decide) (by decide)⟩

end Talmud.ChapterEndingsKiddushin
