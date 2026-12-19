import VerifiedTalmud.ChapterConcordance

/-!
Chapter boundaries in Beitzah, in reading order. The first and last
quotations in each entry come from separate source addresses. Numbering
starts at the first paragraph of this tractate, including each closing.
Only the closing is the subject of the entry. The opening is a witness.
-/
namespace Talmud.ChapterEndingsBeitzah
open Catalog ChapterConcordance

def lengths : List Nat := [412, 259, 183, 139, 158]

/-- Beitzah 2a:1 through 15a:15. An egg. -/
def opening1 : List String := ["מתני׳", "ביצה", "שנולדה", "ביום", "טוב", "בית", "שמאי", "אומרים", "תאכל"]
def closing1 : List String := ["הדרן", "עלך", "ביצה"]

theorem chapter1 (n : Nat) :
    (closing1.take 2 = ["הדרן", "עלך"] ∧
     heading closing1 = ["ביצה"] ∧
     heading closing1 = (opening1.drop 1).take 1) ∧
    (chapterAt lengths n = some 1 ↔ 0 < n ∧ n ≤ 412) := by
  exact ⟨by decide, bounds lengths 0 0 412 n (by decide) (by decide)⟩

/-- Beitzah 15b:1 through 23b:10. A festival. -/
def opening2 : List String := ["מתני׳", "יום", "טוב", "שחל", "להיות", "ערב", "שבת", "לא", "יבשל"]
def closing2 : List String := ["הדרן", "עלך", "יום", "טוב:"]

theorem chapter2 (n : Nat) :
    (closing2.take 2 = ["הדרן", "עלך"] ∧
     heading closing2 = ["יום", "טוב"] ∧
     heading closing2 = (opening2.drop 1).take 2) ∧
    (chapterAt lengths n = some 2 ↔ 412 < n ∧ n ≤ 671) := by
  exact ⟨by decide, bounds lengths 1 412 671 n (by decide) (by decide)⟩

/-- Beitzah 23b:11 through 29b:9. One may not trap. -/
def opening3 : List String := ["מתני׳", "אין", "צדין", "דגים", "מן", "הביברים", "ביו\"ט", "ואין", "נותנין"]
def closing3 : List String := ["הדרן", "עלך", "אין", "צדין"]

theorem chapter3 (n : Nat) :
    (closing3.take 2 = ["הדרן", "עלך"] ∧
     heading closing3 = ["אין", "צדין"] ∧
     heading closing3 = (opening3.drop 1).take 2) ∧
    (chapterAt lengths n = some 3 ↔ 671 < n ∧ n ≤ 854) := by
  exact ⟨by decide, bounds lengths 2 671 854 n (by decide) (by decide)⟩

/-- Beitzah 29b:10 through 35b:6. One who brings. -/
def opening4 : List String := ["מתני׳", "המביא", "כדי", "יין", "ממקום", "למקום", "לא", "יביאם", "בסל"]
def closing4 : List String := ["הדרן", "עלך", "המביא"]

theorem chapter4 (n : Nat) :
    (closing4.take 2 = ["הדרן", "עלך"] ∧
     heading closing4 = ["המביא"] ∧
     heading closing4 = (opening4.drop 1).take 1) ∧
    (chapterAt lengths n = some 4 ↔ 854 < n ∧ n ≤ 993) := by
  exact ⟨by decide, bounds lengths 3 854 993 n (by decide) (by decide)⟩

/-- Beitzah 35b:7 through 40b:4. Lowering fruit. -/
def opening5 : List String := ["מתני׳", "משילין", "פירות", "דרך", "ארובה", "ביו\"ט", "אבל", "לא", "בשבת"]
def closing5 : List String := ["הדרן", "עלך", "משילין", "פירות", "וסליקא", "לה", "מסכת", "ביצה"]

theorem chapter5 (n : Nat) :
    (closing5.take 2 = ["הדרן", "עלך"] ∧
     heading closing5 = ["משילין", "פירות"] ∧
     heading closing5 = (opening5.drop 1).take 2 ∧
     closing5.drop 4 = ["וסליקא", "לה", "מסכת", "ביצה"]) ∧
    (chapterAt lengths n = some 5 ↔ 993 < n ∧ n ≤ 1151) := by
  exact ⟨by decide, bounds lengths 4 993 1151 n (by decide) (by decide)⟩

end Talmud.ChapterEndingsBeitzah
