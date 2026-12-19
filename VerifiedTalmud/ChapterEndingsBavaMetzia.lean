import VerifiedTalmud.ChapterConcordance

/-!
Chapter boundaries in Bava Metzia, in reading order. The first and last
quotations in each entry come from separate source addresses. Numbering
starts at the first paragraph of this tractate, including each closing.
Only the closing is the subject of the entry. The opening is a witness.
-/
namespace Talmud.ChapterEndingsBavaMetzia
open Catalog ChapterConcordance

def lengths : List Nat := [662, 436, 303, 450, 431, 199, 376, 338, 371, 94]

/-- Bava Metzia 2a:1 through 21a:6. Two holding a garment. -/
def opening1 : List String := ["מתני׳", "שנים", "אוחזין", "בטלית", "זה", "אומר", "אני", "מצאתיה", "וזה"]
def closing1 : List String := ["הדרן", "עלך", "שנים", "אוחזין"]

theorem chapter1 (n : Nat) :
    (closing1.take 2 = ["הדרן", "עלך"] ∧
     heading closing1 = ["שנים", "אוחזין"] ∧
     heading closing1 = (opening1.drop 1).take 2) ∧
    (chapterAt lengths n = some 1 ↔ 0 < n ∧ n ≤ 662) := by
  exact ⟨by decide, bounds lengths 0 0 662 n (by decide) (by decide)⟩

/-- Bava Metzia 21a:7 through 33b:6. Which finds?. -/
def opening2 : List String := ["מתני׳", "אלו", "מציאות", "שלו", "ואלו", "חייב", "להכריז"]
def closing2 : List String := ["הדרן", "עלך", "אלו", "מציאות"]

theorem chapter2 (n : Nat) :
    (closing2.take 2 = ["הדרן", "עלך"] ∧
     heading closing2 = ["אלו", "מציאות"] ∧
     heading closing2 = (opening2.drop 1).take 2) ∧
    (chapterAt lengths n = some 2 ↔ 662 < n ∧ n ≤ 1098) := by
  exact ⟨by decide, bounds lengths 1 662 1098 n (by decide) (by decide)⟩

/-- Bava Metzia 33b:7 through 44a:7. The depositor. -/
def opening3 : List String := ["מתני׳", "המפקיד", "אצל", "חבירו", "בהמה", "או", "כלים", "ונגנבו", "או"]
def closing3 : List String := ["הדרן", "עלך", "המפקיד"]

theorem chapter3 (n : Nat) :
    (closing3.take 2 = ["הדרן", "עלך"] ∧
     heading closing3 = ["המפקיד"] ∧
     heading closing3 = (opening3.drop 1).take 1) ∧
    (chapterAt lengths n = some 3 ↔ 1098 < n ∧ n ≤ 1401) := by
  exact ⟨by decide, bounds lengths 2 1098 1401 n (by decide) (by decide)⟩

/-- Bava Metzia 44a:8 through 60b:7. Gold. -/
def opening4 : List String := ["מתני׳", "הזהב", "קונה", "את", "הכסף", "הכסף", "אינו", "קונה", "את"]
def closing4 : List String := ["הדרן", "עלך", "הזהב"]

theorem chapter4 (n : Nat) :
    (closing4.take 2 = ["הדרן", "עלך"] ∧
     heading closing4 = ["הזהב"] ∧
     heading closing4 = (opening4.drop 1).take 1) ∧
    (chapterAt lengths n = some 4 ↔ 1401 < n ∧ n ≤ 1851) := by
  exact ⟨by decide, bounds lengths 3 1401 1851 n (by decide) (by decide)⟩

/-- Bava Metzia 60b:8 through 75b:14. What is interest?. -/
def opening5 : List String := ["מתני׳", "איזהו", "נשך", "ואיזהו", "תרבית"]
def closing5 : List String := ["הדרן", "עלך", "איזהו", "נשך"]

theorem chapter5 (n : Nat) :
    (closing5.take 2 = ["הדרן", "עלך"] ∧
     heading closing5 = ["איזהו", "נשך"] ∧
     heading closing5 = (opening5.drop 1).take 2) ∧
    (chapterAt lengths n = some 5 ↔ 1851 < n ∧ n ≤ 2282) := by
  exact ⟨by decide, bounds lengths 4 1851 2282 n (by decide) (by decide)⟩

/-- Bava Metzia 75b:15 through 83a:11. One who hires artisans. -/
def opening6 : List String := ["מתני׳", "השוכר", "את", "האומנין", "והטעו", "זה", "את", "זה", "אין"]
def closing6 : List String := ["הדרן", "עלך", "השוכר", "את", "האומנין"]

theorem chapter6 (n : Nat) :
    (closing6.take 2 = ["הדרן", "עלך"] ∧
     heading closing6 = ["השוכר", "את", "האומנין"] ∧
     heading closing6 = (opening6.drop 1).take 3) ∧
    (chapterAt lengths n = some 6 ↔ 2282 < n ∧ n ≤ 2481) := by
  exact ⟨by decide, bounds lengths 5 2282 2481 n (by decide) (by decide)⟩

/-- Bava Metzia 83a:12 through 94a:15. One who hires laborers. -/
def opening7 : List String := ["מתני׳", "השוכר", "את", "הפועלים", "ואמר", "להם", "להשכים", "ולהעריב", "מקום"]
def closing7 : List String := ["הדרן", "עלך", "השוכר", "את", "הפועלים"]

theorem chapter7 (n : Nat) :
    (closing7.take 2 = ["הדרן", "עלך"] ∧
     heading closing7 = ["השוכר", "את", "הפועלים"] ∧
     heading closing7 = (opening7.drop 1).take 3) ∧
    (chapterAt lengths n = some 7 ↔ 2481 < n ∧ n ≤ 2857) := by
  exact ⟨by decide, bounds lengths 6 2481 2857 n (by decide) (by decide)⟩

/-- Bava Metzia 94a:16 through 103a:15. The borrower. -/
def opening8 : List String := ["מתני׳", "השואל", "את", "הפרה", "ושאל", "בעליה", "עמה", "או", "שכר"]
def closing8 : List String := ["הדרן", "עלך", "השואל"]

theorem chapter8 (n : Nat) :
    (closing8.take 2 = ["הדרן", "עלך"] ∧
     heading closing8 = ["השואל"] ∧
     heading closing8 = (opening8.drop 1).take 1) ∧
    (chapterAt lengths n = some 8 ↔ 2857 < n ∧ n ≤ 3195) := by
  exact ⟨by decide, bounds lengths 7 2857 3195 n (by decide) (by decide)⟩

/-- Bava Metzia 103a:16 through 116a:9. One who takes a field to cultivate. -/
def opening9 : List String := ["מתני׳", "המקבל", "שדה", "מחבירו", "מקום", "שנהגו", "לקצור", "יקצור", "לעקור"]
def closing9 : List String := ["הדרן", "עלך", "המקבל"]

theorem chapter9 (n : Nat) :
    (closing9.take 2 = ["הדרן", "עלך"] ∧
     heading closing9 = ["המקבל"] ∧
     heading closing9 = (opening9.drop 1).take 1) ∧
    (chapterAt lengths n = some 9 ↔ 3195 < n ∧ n ≤ 3566) := by
  exact ⟨by decide, bounds lengths 8 3195 3566 n (by decide) (by decide)⟩

/-- Bava Metzia 116b:1 through 119a:6. The house and the upper story. -/
def opening10 : List String := ["מתני׳", "הבית", "והעלייה", "של", "שנים", "שנפלו", "שניהם", "חולקין", "בעצים"]
def closing10 : List String := ["הדרן", "עלך", "הבית", "והעלייה", "וסליקא", "לה", "מסכת", "בבא", "מציעא"]

theorem chapter10 (n : Nat) :
    (closing10.take 2 = ["הדרן", "עלך"] ∧
     heading closing10 = ["הבית", "והעלייה"] ∧
     heading closing10 = (opening10.drop 1).take 2 ∧
     closing10.drop 4 = ["וסליקא", "לה", "מסכת", "בבא", "מציעא"]) ∧
    (chapterAt lengths n = some 10 ↔ 3566 < n ∧ n ≤ 3660) := by
  exact ⟨by decide, bounds lengths 9 3566 3660 n (by decide) (by decide)⟩

end Talmud.ChapterEndingsBavaMetzia
