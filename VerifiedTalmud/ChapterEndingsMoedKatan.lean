import VerifiedTalmud.ChapterConcordance

/-!
Chapter boundaries in Moed Katan, in reading order. The first and last
quotations in each entry come from separate source addresses. Numbering
starts at the first paragraph of this tractate, including each closing.
Only the closing is the subject of the entry. The opening is a witness.
-/
namespace Talmud.ChapterEndingsMoedKatan
open Catalog ChapterConcordance

def lengths : List Nat := [341, 86, 599]

/-- Moed Katan 2a:1 through 11a:21. One may irrigate. -/
def opening1 : List String := ["מתני׳", "משקין", "בית", "השלחין", "במועד", "ובשביעית", "בין", "ממעיין", "שיצא"]
def closing1 : List String := ["הדרן", "עלך", "משקין:"]

theorem chapter1 (n : Nat) :
    (closing1.take 2 = ["הדרן", "עלך"] ∧
     heading closing1 = ["משקין"] ∧
     heading closing1 = (opening1.drop 1).take 1) ∧
    (chapterAt lengths n = some 1 ↔ 0 < n ∧ n ≤ 341) := by
  exact ⟨by decide, bounds lengths 0 0 341 n (by decide) (by decide)⟩

/-- Moed Katan 11b:1 through 13b:14. One who turned over olives. -/
def opening2 : List String := ["מתני׳", "מי", "שהפך", "את", "זיתיו", "ואירעו", "אבל", "או", "אונס"]
def closing2 : List String := ["הדרן", "עלך", "מי", "שהפך:"]

theorem chapter2 (n : Nat) :
    (closing2.take 2 = ["הדרן", "עלך"] ∧
     heading closing2 = ["מי", "שהפך"] ∧
     heading closing2 = (opening2.drop 1).take 2) ∧
    (chapterAt lengths n = some 2 ↔ 341 < n ∧ n ≤ 427) := by
  exact ⟨by decide, bounds lengths 1 341 427 n (by decide) (by decide)⟩

/-- Moed Katan 13b:15 through 29a:7. Tractate Moed Katan. -/
def opening3 : List String := ["מתני׳", "ואלו", "מגלחין", "במועד", "הבא", "ממדינת", "הים", "ומבית", "השביה"]
def closing3 : List String := ["הדרן", "עלך", "מסכת", "מועד", "קטן"]

theorem chapter3 (n : Nat) :
    (closing3.take 2 = ["הדרן", "עלך"] ∧
     heading closing3 = ["מסכת", "מועד", "קטן"] ∧
     (opening3.drop 1).take 3 = ["ואלו", "מגלחין", "במועד"] ∧
     heading closing3 ≠ (opening3.drop 1).take 3) ∧
    (chapterAt lengths n = some 3 ↔ 427 < n ∧ n ≤ 1026) := by
  exact ⟨by decide, bounds lengths 2 427 1026 n (by decide) (by decide)⟩

end Talmud.ChapterEndingsMoedKatan
