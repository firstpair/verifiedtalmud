import VerifiedTalmud.ChapterConcordance

/-!
Chapter boundaries in Shevuot, in reading order. The first and last
quotations in each entry come from separate source addresses. Numbering
starts at the first paragraph of this tractate, including each closing.
Only the closing is the subject of the entry. The opening is a witness.
-/
namespace Talmud.ChapterEndingsShevuot
open Catalog ChapterConcordance

def lengths : List Nat := [338, 152, 348, 278, 77, 210, 127, 25]

/-- Shevuot 2a:1 through 14a:11. Two kinds of oaths. -/
def opening1 : List String := ["מתני׳", "שבועות", "שתים", "שהן", "ארבע"]
def closing1 : List String := ["הדרן", "עלך", "שבועות", "שתים:"]

theorem chapter1 (n : Nat) :
    (closing1.take 2 = ["הדרן", "עלך"] ∧
     heading closing1 = ["שבועות", "שתים"] ∧
     heading closing1 = (opening1.drop 1).take 2) ∧
    (chapterAt lengths n = some 1 ↔ 0 < n ∧ n ≤ 338) := by
  exact ⟨by decide, bounds lengths 0 0 338 n (by decide) (by decide)⟩

/-- Shevuot 14a:12 through 19b:12. Awareness of impurity. -/
def opening2 : List String := ["מתני׳", "ידיעות", "הטומאה", "שתים", "שהן", "ארבע", "נטמא", "וידע", "ונעלמה"]
def closing2 : List String := ["הדרן", "עלך", "ידיעות", "הטומאה"]

theorem chapter2 (n : Nat) :
    (closing2.take 2 = ["הדרן", "עלך"] ∧
     heading closing2 = ["ידיעות", "הטומאה"] ∧
     heading closing2 = (opening2.drop 1).take 2) ∧
    (chapterAt lengths n = some 2 ↔ 338 < n ∧ n ≤ 490) := by
  exact ⟨by decide, bounds lengths 1 338 490 n (by decide) (by decide)⟩

/-- Shevuot 19b:13 through 29b:16. The twofold oath. -/
def opening3 : List String := ["מתני׳", "שבועות", "שתים", "שהן", "ארבע", "שבועה", "שאוכל", "ושלא", "אוכל"]
def closing3 : List String := ["הדרן", "עלך", "שבועת", "שתים"]

theorem chapter3 (n : Nat) :
    (closing3.take 2 = ["הדרן", "עלך"] ∧
     heading closing3 = ["שבועת", "שתים"] ∧
     (opening3.drop 1).take 2 = ["שבועות", "שתים"] ∧
     heading closing3 ≠ (opening3.drop 1).take 2) ∧
    (chapterAt lengths n = some 3 ↔ 490 < n ∧ n ≤ 838) := by
  exact ⟨by decide, bounds lengths 2 490 838 n (by decide) (by decide)⟩

/-- Shevuot 30a:1 through 36b:4. The oath of testimony. -/
def opening4 : List String := ["מתני׳", "שבועת", "העדות", "נוהגת", "באנשים", "ולא", "בנשים", "ברחוקין", "ולא"]
def closing4 : List String := ["הדרן", "עלך", "שבועת", "העדות"]

theorem chapter4 (n : Nat) :
    (closing4.take 2 = ["הדרן", "עלך"] ∧
     heading closing4 = ["שבועת", "העדות"] ∧
     heading closing4 = (opening4.drop 1).take 2) ∧
    (chapterAt lengths n = some 4 ↔ 838 < n ∧ n ≤ 1116) := by
  exact ⟨by decide, bounds lengths 3 838 1116 n (by decide) (by decide)⟩

/-- Shevuot 36b:5 through 38b:7. The oath concerning a deposit. -/
def opening5 : List String := ["מתני׳", "שבועת", "הפקדון", "נוהגת", "באנשים", "ובנשים", "ברחוקים", "ובקרובים", "בכשרים"]
def closing5 : List String := ["הדרן", "עלך", "שבועת", "הפקדון:"]

theorem chapter5 (n : Nat) :
    (closing5.take 2 = ["הדרן", "עלך"] ∧
     heading closing5 = ["שבועת", "הפקדון"] ∧
     heading closing5 = (opening5.drop 1).take 2) ∧
    (chapterAt lengths n = some 5 ↔ 1116 < n ∧ n ≤ 1193) := by
  exact ⟨by decide, bounds lengths 4 1116 1193 n (by decide) (by decide)⟩

/-- Shevuot 38b:8 through 44b:7. The oath imposed by judges. -/
def opening6 : List String := ["מתני׳", "שבועת", "הדיינין", "הטענה", "שתי", "כסף", "וההודאה", "בשוה", "פרוטה"]
def closing6 : List String := ["הדרן", "עלך", "שבועת", "הדיינין"]

theorem chapter6 (n : Nat) :
    (closing6.take 2 = ["הדרן", "עלך"] ∧
     heading closing6 = ["שבועת", "הדיינין"] ∧
     heading closing6 = (opening6.drop 1).take 2) ∧
    (chapterAt lengths n = some 6 ↔ 1193 < n ∧ n ≤ 1403) := by
  exact ⟨by decide, bounds lengths 5 1193 1403 n (by decide) (by decide)⟩

/-- Shevuot 44b:8 through 49a:3. All who swear. -/
def opening7 : List String := ["מתני׳", "כל", "הנשבעין", "שבתורה", "נשבעין", "ולא", "משלמין", "ואלו", "נשבעין"]
def closing7 : List String := ["הדרן", "עלך", "כל", "הנשבעין"]

theorem chapter7 (n : Nat) :
    (closing7.take 2 = ["הדרן", "עלך"] ∧
     heading closing7 = ["כל", "הנשבעין"] ∧
     heading closing7 = (opening7.drop 1).take 2) ∧
    (chapterAt lengths n = some 7 ↔ 1403 < n ∧ n ≤ 1530) := by
  exact ⟨by decide, bounds lengths 6 1403 1530 n (by decide) (by decide)⟩

/-- Shevuot 49a:4 through 49b:16. Four custodians. -/
def opening8 : List String := ["מתני׳", "ארבעה", "שומרין", "הן", "שומר", "חנם", "והשואל", "נושא", "שכר"]
def closing8 : List String := ["הדרן", "עלך", "ארבעה", "שומרין", "וסליקא", "לה", "מסכת", "שבועות"]

theorem chapter8 (n : Nat) :
    (closing8.take 2 = ["הדרן", "עלך"] ∧
     heading closing8 = ["ארבעה", "שומרין"] ∧
     heading closing8 = (opening8.drop 1).take 2 ∧
     closing8.drop 4 = ["וסליקא", "לה", "מסכת", "שבועות"]) ∧
    (chapterAt lengths n = some 8 ↔ 1530 < n ∧ n ≤ 1555) := by
  exact ⟨by decide, bounds lengths 7 1530 1555 n (by decide) (by decide)⟩

end Talmud.ChapterEndingsShevuot
