import VerifiedTalmud.ChapterConcordance

/-!
Chapter boundaries in Bava Batra, in reading order. The first and last
quotations in each entry come from separate source addresses. Numbering
starts at the first paragraph of this tractate, including each closing.
Only the closing is the subject of the entry. The opening is a witness.
-/
namespace Talmud.ChapterEndingsBavaBatra
open Catalog ChapterConcordance

def lengths : List Nat := [442, 294, 598, 212, 417, 239, 86, 693, 407, 416]

/-- Bava Batra 2a:1 through 17a:7. The partners. -/
def opening1 : List String := ["מתני׳", "השותפין", "שרצו", "לעשות", "מחיצה", "בחצר", "בונין", "את", "הכותל"]
def closing1 : List String := ["הדרן", "עלך", "השותפין:"]

theorem chapter1 (n : Nat) :
    (closing1.take 2 = ["הדרן", "עלך"] ∧
     heading closing1 = ["השותפין"] ∧
     heading closing1 = (opening1.drop 1).take 1) ∧
    (chapterAt lengths n = some 1 ↔ 0 < n ∧ n ≤ 442) := by
  exact ⟨by decide, bounds lengths 0 0 442 n (by decide) (by decide)⟩

/-- Bava Batra 17a:8 through 27b:24. One may not dig. -/
def opening2 : List String := ["מתני׳", "לא", "יחפור", "אדם", "בור", "סמוך", "לבורו", "של", "חבירו"]
def closing2 : List String := ["הדרן", "עלך", "לא", "יחפור"]

theorem chapter2 (n : Nat) :
    (closing2.take 2 = ["הדרן", "עלך"] ∧
     heading closing2 = ["לא", "יחפור"] ∧
     heading closing2 = (opening2.drop 1).take 2) ∧
    (chapterAt lengths n = some 2 ↔ 442 < n ∧ n ≤ 736) := by
  exact ⟨by decide, bounds lengths 1 442 736 n (by decide) (by decide)⟩

/-- Bava Batra 28a:1 through 60b:22. Possession of houses. -/
def opening3 : List String := ["מתני׳", "חזקת", "הבתים", "והבורות", "והשיחין", "והמערות", "והשובכות", "והמרחצאות", "ובית"]
def closing3 : List String := ["הדרן", "עלך", "חזקת", "הבתים:"]

theorem chapter3 (n : Nat) :
    (closing3.take 2 = ["הדרן", "עלך"] ∧
     heading closing3 = ["חזקת", "הבתים"] ∧
     heading closing3 = (opening3.drop 1).take 2) ∧
    (chapterAt lengths n = some 3 ↔ 736 < n ∧ n ≤ 1334) := by
  exact ⟨by decide, bounds lengths 2 736 1334 n (by decide) (by decide)⟩

/-- Bava Batra 61a:1 through 73a:2. One who sells a house. -/
def opening4 : List String := ["מתני׳", "המוכר", "את", "הבית", "לא", "מכר", "יציע", "ואע\"פ", "שהיא"]
def closing4 : List String := ["הדרן", "עלך", "המוכר", "את", "הבית:"]

theorem chapter4 (n : Nat) :
    (closing4.take 2 = ["הדרן", "עלך"] ∧
     heading closing4 = ["המוכר", "את", "הבית"] ∧
     heading closing4 = (opening4.drop 1).take 3) ∧
    (chapterAt lengths n = some 4 ↔ 1334 < n ∧ n ≤ 1546) := by
  exact ⟨by decide, bounds lengths 3 1334 1546 n (by decide) (by decide)⟩

/-- Bava Batra 73a:3 through 91b:18. One who sells a ship. -/
def opening5 : List String := ["מתני׳", "המוכר", "את", "הספינה", "מכר", "את", "התורן", "ואת", "הנס"]
def closing5 : List String := ["הדרן", "עלך", "המוכר", "את", "הספינה"]

theorem chapter5 (n : Nat) :
    (closing5.take 2 = ["הדרן", "עלך"] ∧
     heading closing5 = ["המוכר", "את", "הספינה"] ∧
     heading closing5 = (opening5.drop 1).take 3) ∧
    (chapterAt lengths n = some 5 ↔ 1546 < n ∧ n ≤ 1963) := by
  exact ⟨by decide, bounds lengths 4 1546 1963 n (by decide) (by decide)⟩

/-- Bava Batra 92a:1 through 102b:8. One who sells produce. -/
def opening6 : List String := ["מתני׳", "המוכר", "פירות", "לחברו", "וזרען", "ולא", "צמחו", "ואפילו", "זרע"]
def closing6 : List String := ["הדרן", "עלך", "המוכר", "פירות"]

theorem chapter6 (n : Nat) :
    (closing6.take 2 = ["הדרן", "עלך"] ∧
     heading closing6 = ["המוכר", "פירות"] ∧
     heading closing6 = (opening6.drop 1).take 2) ∧
    (chapterAt lengths n = some 6 ↔ 1963 < n ∧ n ≤ 2202) := by
  exact ⟨by decide, bounds lengths 5 1963 2202 n (by decide) (by decide)⟩

/-- Bava Batra 102b:9 through 108a:2. Land for a kor of seed. -/
def opening7 : List String := ["מתני׳", "האומר", "לחבירו", "בית", "כור", "עפר", "אני", "מוכר", "לך"]
def closing7 : List String := ["הדרן", "עלך", "בית", "כור"]

theorem chapter7 (n : Nat) :
    (closing7.take 2 = ["הדרן", "עלך"] ∧
     heading closing7 = ["בית", "כור"] ∧
     heading closing7 = (opening7.drop 3).take 2) ∧
    (chapterAt lengths n = some 7 ↔ 2202 < n ∧ n ≤ 2288) := by
  exact ⟨by decide, bounds lengths 6 2202 2288 n (by decide) (by decide)⟩

/-- Bava Batra 108a:3 through 139b:6. Those who inherit. -/
def opening8 : List String := ["מתני׳", "יש", "נוחלין", "ומנחילין", "ויש", "נוחלין", "ולא", "מנחילין", "מנחילין"]
def closing8 : List String := ["הדרן", "עלך", "יש", "נוחלין"]

theorem chapter8 (n : Nat) :
    (closing8.take 2 = ["הדרן", "עלך"] ∧
     heading closing8 = ["יש", "נוחלין"] ∧
     heading closing8 = (opening8.drop 1).take 2) ∧
    (chapterAt lengths n = some 8 ↔ 2288 < n ∧ n ≤ 2981) := by
  exact ⟨by decide, bounds lengths 7 2288 2981 n (by decide) (by decide)⟩

/-- Bava Batra 139b:7 through 159b:16. One who died. -/
def opening9 : List String := ["מתני׳", "מי", "שמת", "והניח", "בנים", "ובנות", "בזמן", "שהנכסים", "מרובין"]
def closing9 : List String := ["הדרן", "עלך", "מי", "שמת"]

theorem chapter9 (n : Nat) :
    (closing9.take 2 = ["הדרן", "עלך"] ∧
     heading closing9 = ["מי", "שמת"] ∧
     heading closing9 = (opening9.drop 1).take 2) ∧
    (chapterAt lengths n = some 9 ↔ 2981 < n ∧ n ≤ 3388) := by
  exact ⟨by decide, bounds lengths 8 2981 3388 n (by decide) (by decide)⟩

/-- Bava Batra 160a:1 through 176b:3. An unfolded document. -/
def opening10 : List String := ["מתני׳", "גט", "פשוט", "עדיו", "מתוכו", "מקושר", "עדיו", "מאחוריו"]
def closing10 : List String := ["הדרן", "עלך", "גט", "פשוט", "וסליקא", "לה", "מסכת", "בבא", "בתרא"]

theorem chapter10 (n : Nat) :
    (closing10.take 2 = ["הדרן", "עלך"] ∧
     heading closing10 = ["גט", "פשוט"] ∧
     heading closing10 = (opening10.drop 1).take 2 ∧
     closing10.drop 4 = ["וסליקא", "לה", "מסכת", "בבא", "בתרא"]) ∧
    (chapterAt lengths n = some 10 ↔ 3388 < n ∧ n ≤ 3804) := by
  exact ⟨by decide, bounds lengths 9 3388 3804 n (by decide) (by decide)⟩

end Talmud.ChapterEndingsBavaBatra
