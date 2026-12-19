import VerifiedTalmud.ChapterConcordance

/-!
Chapter boundaries in Temurah, in reading order. The first and last
quotations in each entry come from separate source addresses. Numbering
starts at the first paragraph of this tractate, including each closing.
Only the closing is the subject of the entry. The opening is a witness.
-/
namespace Talmud.ChapterEndingsTemurah
open Catalog ChapterConcordance

def lengths : List Nat := [394, 131, 159, 101, 112, 142, 111]

/-- Temurah 2a:1 through 13b:17. All can effect substitution. -/
def opening1 : List String := ["מתני׳", "הכל", "ממירין", "אחד", "אנשים", "ואחד", "נשים", "לא", "שאדם"]
def closing1 : List String := ["הדרן", "עלך", "הכל", "ממירין"]

theorem chapter1 (n : Nat) :
    (closing1.take 2 = ["הדרן", "עלך"] ∧
     heading closing1 = ["הכל", "ממירין"] ∧
     heading closing1 = (opening1.drop 1).take 2) ∧
    (chapterAt lengths n = some 1 ↔ 0 < n ∧ n ≤ 394) := by
  exact ⟨by decide, bounds lengths 0 0 394 n (by decide) (by decide)⟩

/-- Temurah 14a:1 through 17b:2. Among the offerings. -/
def opening2 : List String := ["מתני׳", "יש", "בקרבנות", "יחיד", "שאין", "בקרבנות", "הציבור", "ויש", "בקרבנות"]
def closing2 : List String := ["הדרן", "עלך", "יש", "בקרבנות"]

theorem chapter2 (n : Nat) :
    (closing2.take 2 = ["הדרן", "עלך"] ∧
     heading closing2 = ["יש", "בקרבנות"] ∧
     heading closing2 = (opening2.drop 1).take 2) ∧
    (chapterAt lengths n = some 2 ↔ 394 < n ∧ n ≤ 525) := by
  exact ⟨by decide, bounds lengths 1 394 525 n (by decide) (by decide)⟩

/-- Temurah 17b:3 through 21b:14. These are sacred animals. -/
def opening3 : List String := ["מתני׳", "אלו", "קדשים", "שוולדותיהן", "ותמורותיהן", "כיוצא", "בהן", "ולד", "שלמים"]
def closing3 : List String := ["הדרן", "עלך", "אלו", "קדשים"]

theorem chapter3 (n : Nat) :
    (closing3.take 2 = ["הדרן", "עלך"] ∧
     heading closing3 = ["אלו", "קדשים"] ∧
     heading closing3 = (opening3.drop 1).take 2) ∧
    (chapterAt lengths n = some 3 ↔ 525 < n ∧ n ≤ 684) := by
  exact ⟨by decide, bounds lengths 2 525 684 n (by decide) (by decide)⟩

/-- Temurah 21b:15 through 24a:30. The offspring of a sin offering. -/
def opening4 : List String := ["מתני׳", "ולד", "חטאת", "ותמורת", "חטאת", "וחטאת", "שמתו", "בעליה", "ימותו"]
def closing4 : List String := ["הדרן", "עלך", "ולד", "חטאת"]

theorem chapter4 (n : Nat) :
    (closing4.take 2 = ["הדרן", "עלך"] ∧
     heading closing4 = ["ולד", "חטאת"] ∧
     heading closing4 = (opening4.drop 1).take 2) ∧
    (chapterAt lengths n = some 4 ↔ 684 < n ∧ n ≤ 785) := by
  exact ⟨by decide, bounds lengths 3 684 785 n (by decide) (by decide)⟩

/-- Temurah 24b:1 through 27b:19. How may one circumvent the rule?. -/
def opening5 : List String := ["מתני׳", "כיצד", "מערימין", "על", "הבכור", "מבכרת", "שהיתה", "מעוברת", "אומר"]
def closing5 : List String := ["הדרן", "עלך", "כיצד", "מערימין"]

theorem chapter5 (n : Nat) :
    (closing5.take 2 = ["הדרן", "עלך"] ∧
     heading closing5 = ["כיצד", "מערימין"] ∧
     heading closing5 = (opening5.drop 1).take 2) ∧
    (chapterAt lengths n = some 5 ↔ 785 < n ∧ n ≤ 897) := by
  exact ⟨by decide, bounds lengths 4 785 897 n (by decide) (by decide)⟩

/-- Temurah 28a:1 through 31a:12. All that are forbidden. -/
def opening6 : List String := ["מתני׳", "כל", "האסורין", "לגבי", "מזבח", "אוסרין", "בכל", "שהן", "הרובע"]
def closing6 : List String := ["הדרן", "עלך", "כל", "האסורין"]

theorem chapter6 (n : Nat) :
    (closing6.take 2 = ["הדרן", "עלך"] ∧
     heading closing6 = ["כל", "האסורין"] ∧
     heading closing6 = (opening6.drop 1).take 2) ∧
    (chapterAt lengths n = some 6 ↔ 897 < n ∧ n ≤ 1039) := by
  exact ⟨by decide, bounds lengths 5 897 1039 n (by decide) (by decide)⟩

/-- Temurah 31a:13 through 34a:21. Among things consecrated for the altar. -/
def opening7 : List String := ["מתני׳", "יש", "בקדשי", "מזבח", "שאין", "בקדשי", "בדק", "הבית", "ויש"]
def closing7 : List String := ["הדרן", "עלך", "יש", "בקדשי", "מזבח", "וסליקא", "לה", "מסכת", "תמורה"]

theorem chapter7 (n : Nat) :
    (closing7.take 2 = ["הדרן", "עלך"] ∧
     heading closing7 = ["יש", "בקדשי", "מזבח"] ∧
     heading closing7 = (opening7.drop 1).take 3 ∧
     closing7.drop 5 = ["וסליקא", "לה", "מסכת", "תמורה"]) ∧
    (chapterAt lengths n = some 7 ↔ 1039 < n ∧ n ≤ 1150) := by
  exact ⟨by decide, bounds lengths 6 1039 1150 n (by decide) (by decide)⟩

end Talmud.ChapterEndingsTemurah
