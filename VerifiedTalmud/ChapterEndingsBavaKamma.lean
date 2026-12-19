import VerifiedTalmud.ChapterConcordance

/-!
Chapter boundaries in Bava Kamma, in reading order. The first and last
quotations in each entry come from separate source addresses. Numbering
starts at the first paragraph of this tractate, including each closing.
Only the closing is the subject of the entry. The opening is a witness.
-/
namespace Talmud.ChapterEndingsBavaKamma
open Catalog ChapterConcordance

def lengths : List Nat := [627, 329, 364, 371, 349, 247, 701, 387, 572, 367]

/-- Bava Kamma 2a:1 through 17a:12. Four primary causes of damage. -/
def opening1 : List String := ["מתני׳", "ארבעה", "אבות", "נזיקין", "השור", "והבור", "והמבעה", "וההבער"]
def closing1 : List String := ["הדרן", "עלך", "ארבע", "אבות"]

theorem chapter1 (n : Nat) :
    (closing1.take 2 = ["הדרן", "עלך"] ∧
     heading closing1 = ["ארבע", "אבות"] ∧
     (opening1.drop 1).take 2 = ["ארבעה", "אבות"] ∧
     heading closing1 ≠ (opening1.drop 1).take 2) ∧
    (chapterAt lengths n = some 1 ↔ 0 < n ∧ n ≤ 627) := by
  exact ⟨by decide, bounds lengths 0 0 627 n (by decide) (by decide)⟩

/-- Bava Kamma 17a:13 through 27a:12. How does the foot cause damage?. -/
def opening2 : List String := ["מתני׳", "כיצד", "הרגל", "מועדת", "לשבר", "בדרך", "הלוכה", "הבהמה", "מועדת"]
def closing2 : List String := ["הדרן", "עלך", "כיצד", "רגל"]

theorem chapter2 (n : Nat) :
    (closing2.take 2 = ["הדרן", "עלך"] ∧
     heading closing2 = ["כיצד", "רגל"] ∧
     (opening2.drop 1).take 2 = ["כיצד", "הרגל"] ∧
     heading closing2 ≠ (opening2.drop 1).take 2) ∧
    (chapterAt lengths n = some 2 ↔ 627 < n ∧ n ≤ 956) := by
  exact ⟨by decide, bounds lengths 1 627 956 n (by decide) (by decide)⟩

/-- Bava Kamma 27a:13 through 36a:8. One who puts down a jug. -/
def opening3 : List String := ["מתני׳", "המניח", "את", "הכד", "ברה\"ר", "ובא", "אחר", "ונתקל", "בה"]
def closing3 : List String := ["הדרן", "עלך", "המניח"]

theorem chapter3 (n : Nat) :
    (closing3.take 2 = ["הדרן", "עלך"] ∧
     heading closing3 = ["המניח"] ∧
     heading closing3 = (opening3.drop 1).take 1) ∧
    (chapterAt lengths n = some 3 ↔ 956 < n ∧ n ≤ 1320) := by
  exact ⟨by decide, bounds lengths 2 956 1320 n (by decide) (by decide)⟩

/-- Bava Kamma 36a:9 through 46a:6. An ox that gored four or five times. -/
def opening4 : List String := ["מתני׳", "שור", "שנגח", "ארבעה", "וחמשה", "שוורים", "זה", "אחר", "זה"]
def closing4 : List String := ["הדרן", "עלך", "שור", "שנגח", "ארבע", "וחמשה"]

theorem chapter4 (n : Nat) :
    (closing4.take 2 = ["הדרן", "עלך"] ∧
     heading closing4 = ["שור", "שנגח", "ארבע", "וחמשה"] ∧
     (opening4.drop 1).take 4 = ["שור", "שנגח", "ארבעה", "וחמשה"] ∧
     heading closing4 ≠ (opening4.drop 1).take 4) ∧
    (chapterAt lengths n = some 4 ↔ 1320 < n ∧ n ≤ 1691) := by
  exact ⟨by decide, bounds lengths 3 1320 1691 n (by decide) (by decide)⟩

/-- Bava Kamma 46a:7 through 55a:16. An ox that gored a cow. -/
def opening5 : List String := ["מתני׳", "שור", "שנגח", "את", "הפרה", "ונמצא", "עוברה", "בצדה", "ואין"]
def closing5 : List String := ["הדרן", "עלך", "שור", "שנגח", "את", "הפרה"]

theorem chapter5 (n : Nat) :
    (closing5.take 2 = ["הדרן", "עלך"] ∧
     heading closing5 = ["שור", "שנגח", "את", "הפרה"] ∧
     heading closing5 = (opening5.drop 1).take 4) ∧
    (chapterAt lengths n = some 5 ↔ 1691 < n ∧ n ≤ 2040) := by
  exact ⟨by decide, bounds lengths 4 1691 2040 n (by decide) (by decide)⟩

/-- Bava Kamma 55b:1 through 62b:6. One who brings a flock into a pen. -/
def opening6 : List String := ["מתני׳", "הכונס", "צאן", "לדיר", "ונעל", "בפניה", "כראוי", "ויצאה", "והזיקה"]
def closing6 : List String := ["הדרן", "עלך", "הכונס"]

theorem chapter6 (n : Nat) :
    (closing6.take 2 = ["הדרן", "עלך"] ∧
     heading closing6 = ["הכונס"] ∧
     heading closing6 = (opening6.drop 1).take 1) ∧
    (chapterAt lengths n = some 6 ↔ 2040 < n ∧ n ≤ 2287) := by
  exact ⟨by decide, bounds lengths 5 2040 2287 n (by decide) (by decide)⟩

/-- Bava Kamma 62b:7 through 83a:12. The greater payment. -/
def opening7 : List String := ["מתני׳", "מרובה", "מדת", "תשלומי", "כפל", "ממדת", "תשלומי", "ארבעה", "וחמשה"]
def closing7 : List String := ["הדרן", "עלך", "מרובה"]

theorem chapter7 (n : Nat) :
    (closing7.take 2 = ["הדרן", "עלך"] ∧
     heading closing7 = ["מרובה"] ∧
     heading closing7 = (opening7.drop 1).take 1) ∧
    (chapterAt lengths n = some 7 ↔ 2287 < n ∧ n ≤ 2988) := by
  exact ⟨by decide, bounds lengths 6 2287 2988 n (by decide) (by decide)⟩

/-- Bava Kamma 83b:1 through 93a:20. One who injures another. -/
def opening8 : List String := ["מתני׳", "החובל", "בחבירו", "חייב", "עליו", "משום", "חמשה", "דברים", "בנזק"]
def closing8 : List String := ["הדרן", "עלך", "החובל"]

theorem chapter8 (n : Nat) :
    (closing8.take 2 = ["הדרן", "עלך"] ∧
     heading closing8 = ["החובל"] ∧
     heading closing8 = (opening8.drop 1).take 1) ∧
    (chapterAt lengths n = some 8 ↔ 2988 < n ∧ n ≤ 3375) := by
  exact ⟨by decide, bounds lengths 7 2988 3375 n (by decide) (by decide)⟩

/-- Bava Kamma 93b:1 through 111a:21. One who steals wood. -/
def opening9 : List String := ["מתני׳", "הגוזל", "עצים", "ועשאן", "כלים", "צמר", "ועשאן", "בגדים", "משלם"]
def closing9 : List String := ["הדרן", "עלך", "הגוזל", "עצים"]

theorem chapter9 (n : Nat) :
    (closing9.take 2 = ["הדרן", "עלך"] ∧
     heading closing9 = ["הגוזל", "עצים"] ∧
     heading closing9 = (opening9.drop 1).take 2) ∧
    (chapterAt lengths n = some 9 ↔ 3375 < n ∧ n ≤ 3947) := by
  exact ⟨by decide, bounds lengths 8 3375 3947 n (by decide) (by decide)⟩

/-- Bava Kamma 111b:1 through 119b:21. One who steals, second chapter. -/
def opening10 : List String := ["מתני׳", "הגוזל", "ומאכיל", "את", "בניו", "והניח", "לפניהם", "פטורין", "מלשלם"]
def closing10 : List String := ["הדרן", "עלך", "הגוזל", "בתרא", "וסליקא", "לה", "מסכת", "בבא", "קמא"]

theorem chapter10 (n : Nat) :
    (closing10.take 2 = ["הדרן", "עלך"] ∧
     heading closing10 = ["הגוזל", "בתרא"] ∧
     (opening10.drop 1).take 2 = ["הגוזל", "ומאכיל"] ∧
     heading closing10 ≠ (opening10.drop 1).take 2 ∧
     closing10.drop 4 = ["וסליקא", "לה", "מסכת", "בבא", "קמא"]) ∧
    (chapterAt lengths n = some 10 ↔ 3947 < n ∧ n ≤ 4314) := by
  exact ⟨by decide, bounds lengths 9 3947 4314 n (by decide) (by decide)⟩

end Talmud.ChapterEndingsBavaKamma
