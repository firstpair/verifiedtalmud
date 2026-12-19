import VerifiedTalmud.ChapterConcordance

/-!
Chapter boundaries in Pesachim, in reading order. The first and last
quotations in each entry come from separate source addresses. Numbering
starts at the first paragraph of this tractate, including each closing.
Only the closing is the subject of the entry. The opening is a witness.
-/
namespace Talmud.ChapterEndingsPesachim
open Catalog ChapterConcordance

def lengths : List Nat := [595, 597, 285, 183, 221, 254, 449, 221, 192, 522]

/-- Pesachim 2a:1 through 21a:7. The night of the fourteenth. -/
def opening1 : List String := ["מתני׳", "אור", "לארבעה", "עשר", "בודקין", "את", "החמץ", "לאור", "הנר"]
def closing1 : List String := ["הדרן", "עלך", "אור", "לארבעה", "עשר"]

theorem chapter1 (n : Nat) :
    (closing1.take 2 = ["הדרן", "עלך"] ∧
     heading closing1 = ["אור", "לארבעה", "עשר"] ∧
     heading closing1 = (opening1.drop 1).take 3) ∧
    (chapterAt lengths n = some 1 ↔ 0 < n ∧ n ≤ 595) := by
  exact ⟨by decide, bounds lengths 0 0 595 n (by decide) (by decide)⟩

/-- Pesachim 21a:8 through 42a:14. As long as. -/
def opening2 : List String := ["מתני׳", "כל", "שעה", "שמותר", "לאכול", "מאכיל", "לבהמה", "לחיה", "ולעופות"]
def closing2 : List String := ["הדרן", "עלך", "כל", "שעה"]

theorem chapter2 (n : Nat) :
    (closing2.take 2 = ["הדרן", "עלך"] ∧
     heading closing2 = ["כל", "שעה"] ∧
     heading closing2 = (opening2.drop 1).take 2) ∧
    (chapterAt lengths n = some 2 ↔ 595 < n ∧ n ≤ 1192) := by
  exact ⟨by decide, bounds lengths 1 595 1192 n (by decide) (by decide)⟩

/-- Pesachim 42a:15 through 50a:22. These must be removed. -/
def opening3 : List String := ["מתני׳", "ואלו", "עוברין", "בפסח", "כותח", "הבבלי", "ושכר", "המדי", "וחומץ"]
def closing3 : List String := ["הדרן", "עלך", "אלו", "עוברין"]

theorem chapter3 (n : Nat) :
    (closing3.take 2 = ["הדרן", "עלך"] ∧
     heading closing3 = ["אלו", "עוברין"] ∧
     (opening3.drop 1).take 2 = ["ואלו", "עוברין"] ∧
     heading closing3 ≠ (opening3.drop 1).take 2) ∧
    (chapterAt lengths n = some 3 ↔ 1192 < n ∧ n ≤ 1477) := by
  exact ⟨by decide, bounds lengths 2 1192 1477 n (by decide) (by decide)⟩

/-- Pesachim 50a:23 through 57b:3. A place where it is customary. -/
def opening4 : List String := ["מתני׳", "מקום", "שנהגו", "לעשות", "מלאכה", "בערבי", "פסחים", "עד", "חצות"]
def closing4 : List String := ["הדרן", "עלך", "מקום", "שנהגו", "וסליקא", "לה", "פסח", "ראשון"]

theorem chapter4 (n : Nat) :
    (closing4.take 2 = ["הדרן", "עלך"] ∧
     heading closing4 = ["מקום", "שנהגו"] ∧
     heading closing4 = (opening4.drop 1).take 2 ∧
     closing4.drop 4 = ["וסליקא", "לה", "פסח", "ראשון"]) ∧
    (chapterAt lengths n = some 4 ↔ 1477 < n ∧ n ≤ 1660) := by
  exact ⟨by decide, bounds lengths 3 1477 1660 n (by decide) (by decide)⟩

/-- Pesachim 58a:1 through 65b:9. The daily offering is slaughtered. -/
def opening5 : List String := ["מתני׳", "תמיד", "נשחט", "בשמונה", "ומחצה", "וקרב", "בתשעה", "ומחצה", "בערבי"]
def closing5 : List String := ["הדרן", "עלך", "תמיד", "נשחט"]

theorem chapter5 (n : Nat) :
    (closing5.take 2 = ["הדרן", "עלך"] ∧
     heading closing5 = ["תמיד", "נשחט"] ∧
     heading closing5 = (opening5.drop 1).take 2) ∧
    (chapterAt lengths n = some 5 ↔ 1660 < n ∧ n ≤ 1881) := by
  exact ⟨by decide, bounds lengths 4 1660 1881 n (by decide) (by decide)⟩

/-- Pesachim 65b:10 through 73b:16. These matters. -/
def opening6 : List String := ["מתני׳", "אלו", "דברים", "בפסח", "דוחין", "את", "השבת", "שחיטתו", "וזריקת"]
def closing6 : List String := ["הדרן", "עלך", "אלו", "דברים"]

theorem chapter6 (n : Nat) :
    (closing6.take 2 = ["הדרן", "עלך"] ∧
     heading closing6 = ["אלו", "דברים"] ∧
     heading closing6 = (opening6.drop 1).take 2) ∧
    (chapterAt lengths n = some 6 ↔ 1881 < n ∧ n ≤ 2135) := by
  exact ⟨by decide, bounds lengths 5 1881 2135 n (by decide) (by decide)⟩

/-- Pesachim 74a:1 through 86b:13. How does one roast?. -/
def opening7 : List String := ["מתני׳", "כיצד", "צולין", "את", "הפסח", "מביאין", "שפוד", "של", "רמון"]
def closing7 : List String := ["הדרן", "עלך", "כיצד", "צולין"]

theorem chapter7 (n : Nat) :
    (closing7.take 2 = ["הדרן", "עלך"] ∧
     heading closing7 = ["כיצד", "צולין"] ∧
     heading closing7 = (opening7.drop 1).take 2) ∧
    (chapterAt lengths n = some 7 ↔ 2135 < n ∧ n ≤ 2584) := by
  exact ⟨by decide, bounds lengths 6 2135 2584 n (by decide) (by decide)⟩

/-- Pesachim 87a:1 through 92b:3. The woman. -/
def opening8 : List String := ["מתני׳", "האשה", "בזמן", "שהיא", "בבית", "בעלה", "שחט", "עליה", "בעלה"]
def closing8 : List String := ["הדרן", "עלך", "האשה"]

theorem chapter8 (n : Nat) :
    (closing8.take 2 = ["הדרן", "עלך"] ∧
     heading closing8 = ["האשה"] ∧
     heading closing8 = (opening8.drop 1).take 1) ∧
    (chapterAt lengths n = some 8 ↔ 2584 < n ∧ n ≤ 2805) := by
  exact ⟨by decide, bounds lengths 7 2584 2805 n (by decide) (by decide)⟩

/-- Pesachim 92b:4 through 99a:5. One who was impure. -/
def opening9 : List String := ["מתני׳", "מי", "שהיה", "טמא", "או", "בדרך", "רחוקה", "ולא", "עשה"]
def closing9 : List String := ["הדרן", "עלך", "מי", "שהיה", "טמא", "וסליקא", "לה", "פסח", "שני"]

theorem chapter9 (n : Nat) :
    (closing9.take 2 = ["הדרן", "עלך"] ∧
     heading closing9 = ["מי", "שהיה", "טמא"] ∧
     heading closing9 = (opening9.drop 1).take 3 ∧
     closing9.drop 5 = ["וסליקא", "לה", "פסח", "שני"]) ∧
    (chapterAt lengths n = some 9 ↔ 2805 < n ∧ n ≤ 2997) := by
  exact ⟨by decide, bounds lengths 8 2805 2997 n (by decide) (by decide)⟩

/-- Pesachim 99b:1 through 121b:3. Passover eves. -/
def opening10 : List String := ["מתני׳", "ערב", "פסחים", "סמוך", "למנחה", "לא", "יאכל", "אדם", "עד"]
def closing10 : List String := ["הדרן", "עלך", "ערבי", "פסחים", "וסליקא", "לה", "מסכת", "פסחים"]

theorem chapter10 (n : Nat) :
    (closing10.take 2 = ["הדרן", "עלך"] ∧
     heading closing10 = ["ערבי", "פסחים"] ∧
     (opening10.drop 1).take 2 = ["ערב", "פסחים"] ∧
     heading closing10 ≠ (opening10.drop 1).take 2 ∧
     closing10.drop 4 = ["וסליקא", "לה", "מסכת", "פסחים"]) ∧
    (chapterAt lengths n = some 10 ↔ 2997 < n ∧ n ≤ 3519) := by
  exact ⟨by decide, bounds lengths 9 2997 3519 n (by decide) (by decide)⟩

end Talmud.ChapterEndingsPesachim
