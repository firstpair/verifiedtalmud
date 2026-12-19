import VerifiedTalmud.ChapterConcordance

/-!
Chapter boundaries in Meilah, in reading order. The first and last
quotations in each entry come from separate source addresses. Numbering
starts at the first paragraph of this tractate, including each closing.
Only the closing is the subject of the entry. The opening is a witness.
-/
namespace Talmud.ChapterEndingsMeilah
open Catalog ChapterConcordance

def lengths : List Nat := [169, 59, 110, 78, 53, 46]

/-- Meilah 2a:1 through 8a:2. Offerings of the highest sanctity. -/
def opening1 : List String := ["מתני׳", "קדשים", "ששחטן", "בדרום", "מועלין", "בהן", "שחטן", "בדרום", "וקיבל"]
def closing1 : List String := ["הדרן", "עלך", "קדשי", "קדשים"]

theorem chapter1 (n : Nat) :
    (closing1.take 2 = ["הדרן", "עלך"] ∧
     heading closing1 = ["קדשי", "קדשים"] ∧
     (opening1.drop 1).take 3 = ["קדשים", "ששחטן", "בדרום"] ∧
     heading closing1 ≠ (opening1.drop 1).take 2) ∧
    (chapterAt lengths n = some 1 ↔ 0 < n ∧ n ≤ 169) := by
  exact ⟨by decide, bounds lengths 0 0 169 n (by decide) (by decide)⟩

/-- Meilah 8a:3 through 10b:6. A bird as a sin offering. -/
def opening2 : List String := ["מתני׳", "חטאת", "העוף", "מועלין", "בה", "משהוקדשה", "נמלקה", "הוכשרה", "להפסל"]
def closing2 : List String := ["הדרן", "עלך", "חטאת", "העוף"]

theorem chapter2 (n : Nat) :
    (closing2.take 2 = ["הדרן", "עלך"] ∧
     heading closing2 = ["חטאת", "העוף"] ∧
     heading closing2 = (opening2.drop 1).take 2) ∧
    (chapterAt lengths n = some 2 ↔ 169 < n ∧ n ≤ 228) := by
  exact ⟨by decide, bounds lengths 1 169 228 n (by decide) (by decide)⟩

/-- Meilah 10b:7 through 14b:10. The offspring of a sin offering. -/
def opening3 : List String := ["מתני׳", "ולד", "חטאת", "ותמורת", "חטאת", "וחטאת", "שמתו", "בעליה", "ימותו"]
def closing3 : List String := ["הדרן", "עלך", "ולד", "חטאת"]

theorem chapter3 (n : Nat) :
    (closing3.take 2 = ["הדרן", "עלך"] ∧
     heading closing3 = ["ולד", "חטאת"] ∧
     heading closing3 = (opening3.drop 1).take 2) ∧
    (chapterAt lengths n = some 3 ↔ 228 < n ∧ n ≤ 338) := by
  exact ⟨by decide, bounds lengths 2 228 338 n (by decide) (by decide)⟩

/-- Meilah 15a:1 through 18a:7. Things consecrated for the altar. -/
def opening4 : List String := ["מתני׳", "קדשי", "מזבח", "מצטרפין", "זה", "עם", "זה", "למעילה", "ולחייב"]
def closing4 : List String := ["הדרן", "עלך", "קדשי", "מזבח"]

theorem chapter4 (n : Nat) :
    (closing4.take 2 = ["הדרן", "עלך"] ∧
     heading closing4 = ["קדשי", "מזבח"] ∧
     heading closing4 = (opening4.drop 1).take 2) ∧
    (chapterAt lengths n = some 4 ↔ 338 < n ∧ n ≤ 416) := by
  exact ⟨by decide, bounds lengths 3 338 416 n (by decide) (by decide)⟩

/-- Meilah 18a:8 through 20a:11. One who benefits from consecrated property. -/
def opening5 : List String := ["מתני׳", "הנהנה", "מן", "ההקדש", "שוה", "פרוטה", "אע\"פ", "שלא", "פגם"]
def closing5 : List String := ["הדרן", "עלך", "הנהנה", "מן", "ההקדש"]

theorem chapter5 (n : Nat) :
    (closing5.take 2 = ["הדרן", "עלך"] ∧
     heading closing5 = ["הנהנה", "מן", "ההקדש"] ∧
     heading closing5 = (opening5.drop 1).take 3) ∧
    (chapterAt lengths n = some 5 ↔ 416 < n ∧ n ≤ 469) := by
  exact ⟨by decide, bounds lengths 4 416 469 n (by decide) (by decide)⟩

/-- Meilah 20a:12 through 22a:4. An agent who carried out the mission. -/
def opening6 : List String := ["מתני׳", "השליח", "שעשה", "שליחותו", "בעל", "הבית", "מעל", "לא", "עשה"]
def closing6 : List String := ["הדרן", "עלך", "השליח", "שעשה", "שליחותו", "וסליקא", "לה", "מסכת", "מעילה"]

theorem chapter6 (n : Nat) :
    (closing6.take 2 = ["הדרן", "עלך"] ∧
     heading closing6 = ["השליח", "שעשה", "שליחותו"] ∧
     heading closing6 = (opening6.drop 1).take 3 ∧
     closing6.drop 5 = ["וסליקא", "לה", "מסכת", "מעילה"]) ∧
    (chapterAt lengths n = some 6 ↔ 469 < n ∧ n ≤ 515) := by
  exact ⟨by decide, bounds lengths 5 469 515 n (by decide) (by decide)⟩

end Talmud.ChapterEndingsMeilah
