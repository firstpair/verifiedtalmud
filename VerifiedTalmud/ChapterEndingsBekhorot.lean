import VerifiedTalmud.ChapterConcordance

/-!
Chapter boundaries in Bekhorot, in reading order. The first and last
quotations in each entry come from separate source addresses. Numbering
starts at the first paragraph of this tractate, including each closing.
Only the closing is the subject of the entry. The opening is a witness.
-/
namespace Talmud.ChapterEndingsBekhorot
open Catalog ChapterConcordance

def lengths : List Nat := [460, 197, 165, 136, 221, 214, 122, 191, 251]

/-- Bekhorot 2a:1 through 13a:8. One who buys the fetus of a donkey. -/
def opening1 : List String := ["מתני׳", "הלוקח", "עובר", "חמורו", "של", "עובד", "כוכבים", "והמוכר", "לו"]
def closing1 : List String := ["הדרן", "עלך", "הלוקח", "עובר", "חמורו"]

theorem chapter1 (n : Nat) :
    (closing1.take 2 = ["הדרן", "עלך"] ∧
     heading closing1 = ["הלוקח", "עובר", "חמורו"] ∧
     heading closing1 = (opening1.drop 1).take 3) ∧
    (chapterAt lengths n = some 1 ↔ 0 < n ∧ n ≤ 460) := by
  exact ⟨by decide, bounds lengths 0 0 460 n (by decide) (by decide)⟩

/-- Bekhorot 13a:9 through 19b:4. One who buys the fetus of a cow. -/
def opening2 : List String := ["מתני׳", "הלוקח", "עובר", "פרתו", "של", "עובד", "כוכבים", "והמוכר", "לו"]
def closing2 : List String := ["הדרן", "עלך", "הלוקח", "עובר", "פרתו"]

theorem chapter2 (n : Nat) :
    (closing2.take 2 = ["הדרן", "עלך"] ∧
     heading closing2 = ["הלוקח", "עובר", "פרתו"] ∧
     heading closing2 = (opening2.drop 1).take 3) ∧
    (chapterAt lengths n = some 2 ↔ 460 < n ∧ n ≤ 657) := by
  exact ⟨by decide, bounds lengths 1 460 657 n (by decide) (by decide)⟩

/-- Bekhorot 19b:5 through 26b:7. One who buys an animal. -/
def opening3 : List String := ["מתני׳", "הלוקח", "בהמה", "מן", "העובד", "כוכבים", "ואינו", "יודע", "אם"]
def closing3 : List String := ["הדרן", "עלך", "הלוקח", "בהמה"]

theorem chapter3 (n : Nat) :
    (closing3.take 2 = ["הדרן", "עלך"] ∧
     heading closing3 = ["הלוקח", "בהמה"] ∧
     heading closing3 = (opening3.drop 1).take 2) ∧
    (chapterAt lengths n = some 3 ↔ 657 < n ∧ n ≤ 822) := by
  exact ⟨by decide, bounds lengths 2 657 822 n (by decide) (by decide)⟩

/-- Bekhorot 26b:8 through 31a:13. How long are Israelites obligated?. -/
def opening4 : List String := ["מתני׳", "עד", "כמה", "ישראל", "חייבין", "ליטפל", "בבכור", "בדקה", "שלשים"]
def closing4 : List String := ["הדרן", "עלך", "עד", "כמה", "ישראל", "חייבין"]

theorem chapter4 (n : Nat) :
    (closing4.take 2 = ["הדרן", "עלך"] ∧
     heading closing4 = ["עד", "כמה", "ישראל", "חייבין"] ∧
     heading closing4 = (opening4.drop 1).take 4) ∧
    (chapterAt lengths n = some 4 ↔ 822 < n ∧ n ≤ 958) := by
  exact ⟨by decide, bounds lengths 3 822 958 n (by decide) (by decide)⟩

/-- Bekhorot 31a:14 through 37a:14. All disqualified consecrated animals. -/
def opening5 : List String := ["מתני׳", "כל", "פסולי", "המוקדשין", "הנאתן", "להקדש", "נמכרין", "באיטליז", "ונשחטין"]
def closing5 : List String := ["הדרן", "עלך", "כל", "פסולי", "המוקדשין"]

theorem chapter5 (n : Nat) :
    (closing5.take 2 = ["הדרן", "עלך"] ∧
     heading closing5 = ["כל", "פסולי", "המוקדשין"] ∧
     heading closing5 = (opening5.drop 1).take 3) ∧
    (chapterAt lengths n = some 5 ↔ 958 < n ∧ n ≤ 1179) := by
  exact ⟨by decide, bounds lengths 4 958 1179 n (by decide) (by decide)⟩

/-- Bekhorot 37a:15 through 43a:3. For which blemishes?. -/
def opening6 : List String := ["מתני׳", "על", "אלו", "מומין", "שוחטין", "את", "הבכור", "נפגמה", "אזנו"]
def closing6 : List String := ["הדרן", "עלך", "על", "אלו", "מומין"]

theorem chapter6 (n : Nat) :
    (closing6.take 2 = ["הדרן", "עלך"] ∧
     heading closing6 = ["על", "אלו", "מומין"] ∧
     heading closing6 = (opening6.drop 1).take 3) ∧
    (chapterAt lengths n = some 6 ↔ 1179 < n ∧ n ≤ 1393) := by
  exact ⟨by decide, bounds lengths 5 1179 1393 n (by decide) (by decide)⟩

/-- Bekhorot 43a:4 through 46a:4. These blemishes. -/
def opening7 : List String := ["מתני׳", "מומין", "אלו", "בין", "קבועין", "בין", "עוברים", "פוסלין", "באדם"]
def closing7 : List String := ["הדרן", "עלך", "מומין", "אלו"]

theorem chapter7 (n : Nat) :
    (closing7.take 2 = ["הדרן", "עלך"] ∧
     heading closing7 = ["מומין", "אלו"] ∧
     heading closing7 = (opening7.drop 1).take 2) ∧
    (chapterAt lengths n = some 7 ↔ 1393 < n ∧ n ≤ 1515) := by
  exact ⟨by decide, bounds lengths 6 1393 1515 n (by decide) (by decide)⟩

/-- Bekhorot 46a:5 through 52b:18. There is a firstborn. -/
def opening8 : List String := ["מתני׳", "יש", "בכור", "לנחלה", "ואינו", "בכור", "לכהן", "בכור", "לכהן"]
def closing8 : List String := ["הדרן", "עלך", "יש", "בכור"]

theorem chapter8 (n : Nat) :
    (closing8.take 2 = ["הדרן", "עלך"] ∧
     heading closing8 = ["יש", "בכור"] ∧
     heading closing8 = (opening8.drop 1).take 2) ∧
    (chapterAt lengths n = some 8 ↔ 1515 < n ∧ n ≤ 1706) := by
  exact ⟨by decide, bounds lengths 7 1515 1706 n (by decide) (by decide)⟩

/-- Bekhorot 53a:1 through 61a:14. The animal tithe. -/
def opening9 : List String := ["מתני׳", "מעשר", "בהמה", "נוהג", "בארץ", "ובחוצה", "לארץ", "בפני", "הבית"]
def closing9 : List String := ["הדרן", "עלך", "מעשר", "בהמה", "וסליקא", "ליה", "מסכת", "בכורות"]

theorem chapter9 (n : Nat) :
    (closing9.take 2 = ["הדרן", "עלך"] ∧
     heading closing9 = ["מעשר", "בהמה"] ∧
     heading closing9 = (opening9.drop 1).take 2 ∧
     closing9.drop 4 = ["וסליקא", "ליה", "מסכת", "בכורות"]) ∧
    (chapterAt lengths n = some 9 ↔ 1706 < n ∧ n ≤ 1957) := by
  exact ⟨by decide, bounds lengths 8 1706 1957 n (by decide) (by decide)⟩

end Talmud.ChapterEndingsBekhorot
