import VerifiedTalmud.ChapterConcordance

/-!
Chapter boundaries in Arakhin, in reading order. The first and last
quotations in each entry come from separate source addresses. Numbering
starts at the first paragraph of this tractate, including each closing.
Only the closing is the subject of the entry. The opening is a witness.
-/
namespace Talmud.ChapterEndingsArakhin
open Catalog ChapterConcordance

def lengths : List Nat := [227, 192, 153, 65, 99, 86, 101, 87, 173]

/-- Arakhin 2a:1 through 7b:14. Everyone can make a valuation vow. -/
def opening1 : List String := ["מתני׳", "הכל", "מעריכין", "ונערכין", "נודרין", "ונידרין", "כהנים", "לוים", "וישראלים"]
def closing1 : List String := ["הדרן", "עלך", "הכל", "מעריכין:"]

theorem chapter1 (n : Nat) :
    (closing1.take 2 = ["הדרן", "עלך"] ∧
     heading closing1 = ["הכל", "מעריכין"] ∧
     heading closing1 = (opening1.drop 1).take 2) ∧
    (chapterAt lengths n = some 1 ↔ 0 < n ∧ n ≤ 227) := by
  exact ⟨by decide, bounds lengths 0 0 227 n (by decide) (by decide)⟩

/-- Arakhin 7b:15 through 13b:16. No valuation below the minimum. -/
def opening2 : List String := ["מתני׳", "אין", "נערכין", "פחות", "מסלע", "ולא", "יתר", "על", "חמשים"]
def closing2 : List String := ["הדרן", "עלך", "אין", "נערכין:"]

theorem chapter2 (n : Nat) :
    (closing2.take 2 = ["הדרן", "עלך"] ∧
     heading closing2 = ["אין", "נערכין"] ∧
     heading closing2 = (opening2.drop 1).take 2) ∧
    (chapterAt lengths n = some 2 ↔ 227 < n ∧ n ≤ 419) := by
  exact ⟨by decide, bounds lengths 1 227 419 n (by decide) (by decide)⟩

/-- Arakhin 13b:17 through 17a:8. Among the laws of valuations. -/
def opening3 : List String := ["מתני׳", "יש", "בערכין", "להקל", "ולהחמיר", "ובשדה", "אחוזה", "להקל", "ולהחמיר"]
def closing3 : List String := ["הדרן", "עלך", "יש", "בערכין"]

theorem chapter3 (n : Nat) :
    (closing3.take 2 = ["הדרן", "עלך"] ∧
     heading closing3 = ["יש", "בערכין"] ∧
     heading closing3 = (opening3.drop 1).take 2) ∧
    (chapterAt lengths n = some 3 ↔ 419 < n ∧ n ≤ 572) := by
  exact ⟨by decide, bounds lengths 2 419 572 n (by decide) (by decide)⟩

/-- Arakhin 17a:9 through 19a:3. According to one’s means. -/
def opening4 : List String := ["מתני׳", "השג", "יד", "בנודר", "והשנים", "בנידר", "והערכין", "בנערך", "והערך"]
def closing4 : List String := ["הדרן", "עלך", "השג", "יד"]

theorem chapter4 (n : Nat) :
    (closing4.take 2 = ["הדרן", "עלך"] ∧
     heading closing4 = ["השג", "יד"] ∧
     heading closing4 = (opening4.drop 1).take 2) ∧
    (chapterAt lengths n = some 4 ↔ 572 < n ∧ n ≤ 637) := by
  exact ⟨by decide, bounds lengths 3 572 637 n (by decide) (by decide)⟩

/-- Arakhin 19a:4 through 21b:12. One who pledges their weight. -/
def opening5 : List String := ["מתני׳", "האומר", "משקלי", "עלי", "נותן", "משקלו", "אם", "כסף", "כסף"]
def closing5 : List String := ["הדרן", "עלך", "האומר", "משקלי"]

theorem chapter5 (n : Nat) :
    (closing5.take 2 = ["הדרן", "עלך"] ∧
     heading closing5 = ["האומר", "משקלי"] ∧
     heading closing5 = (opening5.drop 1).take 2) ∧
    (chapterAt lengths n = some 5 ↔ 637 < n ∧ n ≤ 736) := by
  exact ⟨by decide, bounds lengths 4 637 736 n (by decide) (by decide)⟩

/-- Arakhin 21b:13 through 24a:11. Appraising the orphans’ property. -/
def opening6 : List String := ["מתני׳", "שום", "היתומים", "שלשים", "יום", "ושום", "ההקדש", "ששים", "יום"]
def closing6 : List String := ["הדרן", "עלך", "שום", "היתומים"]

theorem chapter6 (n : Nat) :
    (closing6.take 2 = ["הדרן", "עלך"] ∧
     heading closing6 = ["שום", "היתומים"] ∧
     heading closing6 = (opening6.drop 1).take 2) ∧
    (chapterAt lengths n = some 6 ↔ 736 < n ∧ n ≤ 822) := by
  exact ⟨by decide, bounds lengths 5 736 822 n (by decide) (by decide)⟩

/-- Arakhin 24a:12 through 27a:6. One may not consecrate. -/
def opening7 : List String := ["מתני׳", "אין", "מקדישין", "לפני", "היובל", "פחות", "משתי", "שנים", "ולא"]
def closing7 : List String := ["הדרן", "עלך", "אין", "מקדישין"]

theorem chapter7 (n : Nat) :
    (closing7.take 2 = ["הדרן", "עלך"] ∧
     heading closing7 = ["אין", "מקדישין"] ∧
     heading closing7 = (opening7.drop 1).take 2) ∧
    (chapterAt lengths n = some 7 ↔ 822 < n ∧ n ≤ 923) := by
  exact ⟨by decide, bounds lengths 6 822 923 n (by decide) (by decide)⟩

/-- Arakhin 27a:7 through 29a:24. One who consecrates a field. -/
def opening8 : List String := ["מתני׳", "המקדיש", "את", "שדהו", "בשעה", "שאין", "היובל", "אומר", "לו"]
def closing8 : List String := ["הדרן", "עלך", "המקדיש", "שדהו"]

theorem chapter8 (n : Nat) :
    (closing8.take 2 = ["הדרן", "עלך"] ∧
     heading closing8 = ["המקדיש", "שדהו"] ∧
     (opening8.drop 1).take 3 = ["המקדיש", "את", "שדהו"] ∧
     heading closing8 ≠ (opening8.drop 1).take 2) ∧
    (chapterAt lengths n = some 8 ↔ 923 < n ∧ n ≤ 1010) := by
  exact ⟨by decide, bounds lengths 7 923 1010 n (by decide) (by decide)⟩

/-- Arakhin 29b:1 through 34a:9. One who sells a field. -/
def opening9 : List String := ["מתני׳", "המוכר", "את", "שדהו", "בשעת", "היובל", "אינו", "מותר", "לגאול"]
def closing9 : List String := ["הדרן", "עלך", "המוכר", "שדהו", "וסליקא", "לן", "מסכת", "ערכין"]

theorem chapter9 (n : Nat) :
    (closing9.take 2 = ["הדרן", "עלך"] ∧
     heading closing9 = ["המוכר", "שדהו"] ∧
     (opening9.drop 1).take 3 = ["המוכר", "את", "שדהו"] ∧
     heading closing9 ≠ (opening9.drop 1).take 2 ∧
     closing9.drop 4 = ["וסליקא", "לן", "מסכת", "ערכין"]) ∧
    (chapterAt lengths n = some 9 ↔ 1010 < n ∧ n ≤ 1183) := by
  exact ⟨by decide, bounds lengths 8 1010 1183 n (by decide) (by decide)⟩

end Talmud.ChapterEndingsArakhin
