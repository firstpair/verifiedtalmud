import VerifiedTalmud.ChapterConcordance

/-!
Chapter boundaries in Tamid, in reading order. The first and last
quotations in each entry come from separate source addresses. Numbering
starts at the first paragraph of this tractate, including each closing.
Only the closing is the subject of the entry. The opening is a witness.
-/
namespace Talmud.ChapterEndingsTamid
open Catalog ChapterConcordance

def lengths : List Nat := [80, 30, 18, 48, 12, 7, 12]

/-- Tamid 25b:1 through 28b:7. In three places. -/
def opening1 : List String := ["מתני׳", "בשלשה", "מקומות", "הכהנים", "שומרים", "בבית", "המקדש", "בית", "אבטינס"]
def closing1 : List String := ["הדרן", "עלך", "בשלשה", "מקומות"]

theorem chapter1 (n : Nat) :
    (closing1.take 2 = ["הדרן", "עלך"] ∧
     heading closing1 = ["בשלשה", "מקומות"] ∧
     heading closing1 = (opening1.drop 1).take 2) ∧
    (chapterAt lengths n = some 1 ↔ 0 < n ∧ n ≤ 80) := by
  exact ⟨by decide, bounds lengths 0 0 80 n (by decide) (by decide)⟩

/-- Tamid 28b:8 through 30a:4. His fellow priests saw him. -/
def opening2 : List String := ["מתני׳", "ראוהו", "אחיו", "שירד", "והם", "רצים", "ובאים", "מהרו", "וקדשו"]
def closing2 : List String := ["הדרן", "עלך", "ראוהו", "אחיו"]

theorem chapter2 (n : Nat) :
    (closing2.take 2 = ["הדרן", "עלך"] ∧
     heading closing2 = ["ראוהו", "אחיו"] ∧
     heading closing2 = (opening2.drop 1).take 2) ∧
    (chapterAt lengths n = some 2 ↔ 80 < n ∧ n ≤ 110) := by
  exact ⟨by decide, bounds lengths 1 80 110 n (by decide) (by decide)⟩

/-- Tamid 30a:5 through 30b:12. The supervisor said to them. -/
def opening3 : List String := ["מתני׳", "אמר", "להן", "הממונה", "בואו", "והפיסו", "מי", "השוחט", "ומי"]
def closing3 : List String := ["הדרן", "עלך", "אמר", "להם", "הממונה"]

theorem chapter3 (n : Nat) :
    (closing3.take 2 = ["הדרן", "עלך"] ∧
     heading closing3 = ["אמר", "להם", "הממונה"] ∧
     (opening3.drop 1).take 3 = ["אמר", "להן", "הממונה"] ∧
     heading closing3 ≠ (opening3.drop 1).take 3) ∧
    (chapterAt lengths n = some 3 ↔ 110 < n ∧ n ≤ 128) := by
  exact ⟨by decide, bounds lengths 2 110 128 n (by decide) (by decide)⟩

/-- Tamid 30b:13 through 32b:7. They would not bind. -/
def opening4 : List String := ["מתני׳", "לא", "היו", "כופתין", "את", "הטלה", "אלא", "מעקידין", "אותו"]
def closing4 : List String := ["הדרן", "עלך", "לא", "היו", "כופתין"]

theorem chapter4 (n : Nat) :
    (closing4.take 2 = ["הדרן", "עלך"] ∧
     heading closing4 = ["לא", "היו", "כופתין"] ∧
     heading closing4 = (opening4.drop 1).take 3) ∧
    (chapterAt lengths n = some 4 ↔ 128 < n ∧ n ≤ 176) := by
  exact ⟨by decide, bounds lengths 3 128 176 n (by decide) (by decide)⟩

/-- Tamid 32b:8 through 33a:7. The supervisor said to them. -/
def opening5 : List String := ["א", "אמר", "להם", "הממונה", "ברכו", "ברכה", "אחת", "והם", "ברכו"]
def closing5 : List String := ["הדרן", "עלך", "אמר", "להם", "הממונה"]

theorem chapter5 (n : Nat) :
    (closing5.take 2 = ["הדרן", "עלך"] ∧
     heading closing5 = ["אמר", "להם", "הממונה"] ∧
     heading closing5 = (opening5.drop 1).take 3) ∧
    (chapterAt lengths n = some 5 ↔ 176 < n ∧ n ≤ 188) := by
  exact ⟨by decide, bounds lengths 4 176 188 n (by decide) (by decide)⟩

/-- Tamid 33a:8 through 33a:14. They began to ascend. -/
def opening6 : List String := ["א", "החלו", "עולים", "במעלות", "האולם", "מי", "שזכו", "בדישון", "מזבח"]
def closing6 : List String := ["הדרן", "עלך", "החלו", "עולים"]

theorem chapter6 (n : Nat) :
    (closing6.take 2 = ["הדרן", "עלך"] ∧
     heading closing6 = ["החלו", "עולים"] ∧
     heading closing6 = (opening6.drop 1).take 2) ∧
    (chapterAt lengths n = some 6 ↔ 188 < n ∧ n ≤ 195) := by
  exact ⟨by decide, bounds lengths 5 188 195 n (by decide) (by decide)⟩

/-- Tamid 33b:1 through 33b:12. When the high priest. -/
def opening7 : List String := ["א", "בזמן", "שכ\"ג", "נכנס", "להשתחות", "שלשה", "אוחזין", "בו", "אחד"]
def closing7 : List String := ["הדרן", "עלך", "בזמן", "שכהן", "גדול", "וסליקא", "לה", "מסכת", "תמיד"]

theorem chapter7 (n : Nat) :
    (closing7.take 2 = ["הדרן", "עלך"] ∧
     heading closing7 = ["בזמן", "שכהן", "גדול"] ∧
     (opening7.drop 1).take 2 = ["בזמן", "שכ\"ג"] ∧
     heading closing7 ≠ (opening7.drop 1).take 3 ∧
     closing7.drop 5 = ["וסליקא", "לה", "מסכת", "תמיד"]) ∧
    (chapterAt lengths n = some 7 ↔ 195 < n ∧ n ≤ 207) := by
  exact ⟨by decide, bounds lengths 6 195 207 n (by decide) (by decide)⟩

end Talmud.ChapterEndingsTamid
