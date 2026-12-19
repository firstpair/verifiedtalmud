import VerifiedTalmud.ChapterConcordance

/-!
Chapter boundaries in Zevachim, in reading order. The first and last
quotations in each entry come from separate source addresses. Numbering
starts at the first paragraph of this tractate, including each closing.
Only the closing is the subject of the entry. The opening is a witness.
-/
namespace Talmud.ChapterEndingsZevachim
open Catalog ChapterConcordance

def lengths : List Nat := [590, 508, 152, 301, 326, 229, 148, 293, 160, 117, 188, 280, 235, 290]

/-- Zevachim 2a:1 through 15b:8. All animal offerings. -/
def opening1 : List String := ["מתני׳", "כל", "הזבחים", "שנזבחו", "שלא", "לשמן", "כשרים", "אלא", "שלא"]
def closing1 : List String := ["הדרן", "עלך", "כל", "הזבחים:"]

theorem chapter1 (n : Nat) :
    (closing1.take 2 = ["הדרן", "עלך"] ∧
     heading closing1 = ["כל", "הזבחים"] ∧
     heading closing1 = (opening1.drop 1).take 2) ∧
    (chapterAt lengths n = some 1 ↔ 0 < n ∧ n ≤ 590) := by
  exact ⟨by decide, bounds lengths 0 0 590 n (by decide) (by decide)⟩

/-- Zevachim 15b:9 through 31b:13. All offerings whose blood was received. -/
def opening2 : List String := ["מתני׳", "כל", "הזבחים", "שקבלו", "דמן", "זר", "אונן", "טבול", "יום"]
def closing2 : List String := ["הדרן", "עלך", "כל", "הזבחים", "שקבלו", "דמן:"]

theorem chapter2 (n : Nat) :
    (closing2.take 2 = ["הדרן", "עלך"] ∧
     heading closing2 = ["כל", "הזבחים", "שקבלו", "דמן"] ∧
     heading closing2 = (opening2.drop 1).take 4) ∧
    (chapterAt lengths n = some 2 ↔ 590 < n ∧ n ≤ 1098) := by
  exact ⟨by decide, bounds lengths 1 590 1098 n (by decide) (by decide)⟩

/-- Zevachim 31b:14 through 36b:15. All who are disqualified. -/
def opening3 : List String := ["מתני׳", "כל", "הפסולין", "ששחטו", "שחיטתן", "כשרה", "שהשחיטה", "כשרה", "בזרים"]
def closing3 : List String := ["הדרן", "עלך", "כל", "הפסולין:"]

theorem chapter3 (n : Nat) :
    (closing3.take 2 = ["הדרן", "עלך"] ∧
     heading closing3 = ["כל", "הפסולין"] ∧
     heading closing3 = (opening3.drop 1).take 2) ∧
    (chapterAt lengths n = some 3 ↔ 1098 < n ∧ n ≤ 1250) := by
  exact ⟨by decide, bounds lengths 2 1098 1250 n (by decide) (by decide)⟩

/-- Zevachim 36b:16 through 47a:11. The school of Shammai. -/
def opening4 : List String := ["מתני׳", "בית", "שמאי", "אומרים", "כל", "הניתנין", "על", "מזבח", "החיצון"]
def closing4 : List String := ["הדרן", "עלך", "בית", "שמאי"]

theorem chapter4 (n : Nat) :
    (closing4.take 2 = ["הדרן", "עלך"] ∧
     heading closing4 = ["בית", "שמאי"] ∧
     heading closing4 = (opening4.drop 1).take 2) ∧
    (chapterAt lengths n = some 4 ↔ 1250 < n ∧ n ≤ 1551) := by
  exact ⟨by decide, bounds lengths 3 1250 1551 n (by decide) (by decide)⟩

/-- Zevachim 47a:12 through 57b:12. Where is their place?. -/
def opening5 : List String := ["מתני׳", "איזהו", "מקומן", "של", "זבחים", "קדשי", "קדשים", "שחיטתן", "בצפון"]
def closing5 : List String := ["הדרן", "עלך", "איזהו", "מקומן"]

theorem chapter5 (n : Nat) :
    (closing5.take 2 = ["הדרן", "עלך"] ∧
     heading closing5 = ["איזהו", "מקומן"] ∧
     heading closing5 = (opening5.drop 1).take 2) ∧
    (chapterAt lengths n = some 5 ↔ 1551 < n ∧ n ≤ 1877) := by
  exact ⟨by decide, bounds lengths 4 1551 1877 n (by decide) (by decide)⟩

/-- Zevachim 58a:1 through 66a:6. Offerings of the highest sanctity. -/
def opening6 : List String := ["מתני׳", "קדשי", "קדשים", "ששחטן", "בראש", "המזבח", "רבי", "יוסי", "אומר"]
def closing6 : List String := ["הדרן", "עלך", "קדשי", "קדשים"]

theorem chapter6 (n : Nat) :
    (closing6.take 2 = ["הדרן", "עלך"] ∧
     heading closing6 = ["קדשי", "קדשים"] ∧
     heading closing6 = (opening6.drop 1).take 2) ∧
    (chapterAt lengths n = some 6 ↔ 1877 < n ∧ n ≤ 2106) := by
  exact ⟨by decide, bounds lengths 5 1877 2106 n (by decide) (by decide)⟩

/-- Zevachim 66a:7 through 70b:14. A bird as a sin offering. -/
def opening7 : List String := ["מתני'", "חטאת", "העוף", "שעשאה", "למטה", "כמעשה", "חטאת", "לשם", "חטאת"]
def closing7 : List String := ["הדרן", "עלך", "חטאת", "העוף"]

theorem chapter7 (n : Nat) :
    (closing7.take 2 = ["הדרן", "עלך"] ∧
     heading closing7 = ["חטאת", "העוף"] ∧
     heading closing7 = (opening7.drop 1).take 2) ∧
    (chapterAt lengths n = some 7 ↔ 2106 < n ∧ n ≤ 2254) := by
  exact ⟨by decide, bounds lengths 6 2106 2254 n (by decide) (by decide)⟩

/-- Zevachim 70b:15 through 83a:14. All offerings that became mixed. -/
def opening8 : List String := ["מתני׳", "כל", "הזבחים", "שנתערבו", "בחטאות", "המתות", "או", "בשור", "הנסקל"]
def closing8 : List String := ["הדרן", "עלך", "כל", "הזבחים", "שנתערבו"]

theorem chapter8 (n : Nat) :
    (closing8.take 2 = ["הדרן", "עלך"] ∧
     heading closing8 = ["כל", "הזבחים", "שנתערבו"] ∧
     heading closing8 = (opening8.drop 1).take 3) ∧
    (chapterAt lengths n = some 8 ↔ 2254 < n ∧ n ≤ 2547) := by
  exact ⟨by decide, bounds lengths 7 2254 2547 n (by decide) (by decide)⟩

/-- Zevachim 83a:15 through 88b:15. The altar sanctifies. -/
def opening9 : List String := ["מתני'", "המזבח", "מקדש", "[את]", "הראוי", "לו"]
def closing9 : List String := ["הדרן", "עלך", "המזבח", "מקדש"]

theorem chapter9 (n : Nat) :
    (closing9.take 2 = ["הדרן", "עלך"] ∧
     heading closing9 = ["המזבח", "מקדש"] ∧
     heading closing9 = (opening9.drop 1).take 2) ∧
    (chapterAt lengths n = some 9 ↔ 2547 < n ∧ n ≤ 2707) := by
  exact ⟨by decide, bounds lengths 8 2547 2707 n (by decide) (by decide)⟩

/-- Zevachim 89a:1 through 92a:5. Whatever is more frequent. -/
def opening10 : List String := ["מתני׳", "כל", "התדיר", "מחבירו", "קודם", "את", "חבירו", "התמידין", "קודמין"]
def closing10 : List String := ["הדרן", "עלך", "כל", "התדיר"]

theorem chapter10 (n : Nat) :
    (closing10.take 2 = ["הדרן", "עלך"] ∧
     heading closing10 = ["כל", "התדיר"] ∧
     heading closing10 = (opening10.drop 1).take 2) ∧
    (chapterAt lengths n = some 10 ↔ 2707 < n ∧ n ≤ 2824) := by
  exact ⟨by decide, bounds lengths 9 2707 2824 n (by decide) (by decide)⟩

/-- Zevachim 92a:6 through 98b:5. Blood of a sin offering. -/
def opening11 : List String := ["מתני׳", "דם", "חטאת", "שנתז", "על", "הבגד", "הרי", "זה", "טעון"]
def closing11 : List String := ["הדרן", "עלך", "דם", "חטאת"]

theorem chapter11 (n : Nat) :
    (closing11.take 2 = ["הדרן", "עלך"] ∧
     heading closing11 = ["דם", "חטאת"] ∧
     heading closing11 = (opening11.drop 1).take 2) ∧
    (chapterAt lengths n = some 11 ↔ 2824 < n ∧ n ≤ 3012) := by
  exact ⟨by decide, bounds lengths 10 2824 3012 n (by decide) (by decide)⟩

/-- Zevachim 98b:6 through 106a:8. One who immersed today. -/
def opening12 : List String := ["מתני׳", "טבול", "יום", "ומחוסר", "כיפורים", "אינן", "חולקין", "בקדשים", "לאכול"]
def closing12 : List String := ["הדרן", "עלך", "טבול", "יום"]

theorem chapter12 (n : Nat) :
    (closing12.take 2 = ["הדרן", "עלך"] ∧
     heading closing12 = ["טבול", "יום"] ∧
     heading closing12 = (opening12.drop 1).take 2) ∧
    (chapterAt lengths n = some 12 ↔ 3012 < n ∧ n ≤ 3292) := by
  exact ⟨by decide, bounds lengths 11 3012 3292 n (by decide) (by decide)⟩

/-- Zevachim 106a:9 through 112a:10. One who slaughters and offers up. -/
def opening13 : List String := ["מתני׳", "השוחט", "והמעלה", "בחוץ", "חייב", "על", "השחיטה", "וחייב", "על"]
def closing13 : List String := ["הדרן", "עלך", "השוחט", "והמעלה"]

theorem chapter13 (n : Nat) :
    (closing13.take 2 = ["הדרן", "עלך"] ∧
     heading closing13 = ["השוחט", "והמעלה"] ∧
     heading closing13 = (opening13.drop 1).take 2) ∧
    (chapterAt lengths n = some 13 ↔ 3292 < n ∧ n ≤ 3527) := by
  exact ⟨by decide, bounds lengths 12 3292 3527 n (by decide) (by decide)⟩

/-- Zevachim 112a:11 through 120b:3. The red heifer. -/
def opening14 : List String := ["מתני׳", "פרת", "חטאת", "ששרפה", "חוץ", "מגתה", "וכן", "שעיר", "המשתלח"]
def closing14 : List String := ["הדרן", "עלך", "פרת", "חטאת", "וסליקא", "לה", "מסכת", "זבחים"]

theorem chapter14 (n : Nat) :
    (closing14.take 2 = ["הדרן", "עלך"] ∧
     heading closing14 = ["פרת", "חטאת"] ∧
     heading closing14 = (opening14.drop 1).take 2 ∧
     closing14.drop 4 = ["וסליקא", "לה", "מסכת", "זבחים"]) ∧
    (chapterAt lengths n = some 14 ↔ 3527 < n ∧ n ≤ 3817) := by
  exact ⟨by decide, bounds lengths 13 3527 3817 n (by decide) (by decide)⟩

end Talmud.ChapterEndingsZevachim
