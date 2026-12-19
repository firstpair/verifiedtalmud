import VerifiedTalmud.ChapterConcordance

/-!
Chapter boundaries in Avodah Zarah, in reading order. The first and last
quotations in each entry come from separate source addresses. Numbering
starts at the first paragraph of this tractate, including each closing.
Only the closing is the subject of the entry. The opening is a witness.
-/
namespace Talmud.ChapterEndingsAvodahZarah
open Catalog ChapterConcordance

def lengths : List Nat := [588, 541, 310, 315, 377]

/-- Avodah Zarah 2a:1 through 22a:10. Before their festivals. -/
def opening1 : List String := ["מתני׳", "לפני", "אידיהן", "של", "עובדי", "כוכבים", "שלשה", "ימים", "אסור"]
def closing1 : List String := ["הדרן", "עלך", "לפני", "אידיהן"]

theorem chapter1 (n : Nat) :
    (closing1.take 2 = ["הדרן", "עלך"] ∧
     heading closing1 = ["לפני", "אידיהן"] ∧
     heading closing1 = (opening1.drop 1).take 2) ∧
    (chapterAt lengths n = some 1 ↔ 0 < n ∧ n ≤ 588) := by
  exact ⟨by decide, bounds lengths 0 0 588 n (by decide) (by decide)⟩

/-- Avodah Zarah 22a:11 through 40b:11. One may not leave animals. -/
def opening2 : List String := ["מתני׳", "אין", "מעמידין", "בהמה", "בפונדקאות", "של", "עובדי", "כוכבים", "מפני"]
def closing2 : List String := ["הדרן", "עלך", "אין", "מעמידין"]

theorem chapter2 (n : Nat) :
    (closing2.take 2 = ["הדרן", "עלך"] ∧
     heading closing2 = ["אין", "מעמידין"] ∧
     heading closing2 = (opening2.drop 1).take 2) ∧
    (chapterAt lengths n = some 2 ↔ 588 < n ∧ n ≤ 1129) := by
  exact ⟨by decide, bounds lengths 1 588 1129 n (by decide) (by decide)⟩

/-- Avodah Zarah 40b:12 through 49b:17. All the images. -/
def opening3 : List String := ["מתני׳", "כל", "הצלמים", "אסורין", "מפני", "שהן", "נעבדין", "פעם", "אחת"]
def closing3 : List String := ["הדרן", "עלך", "כל", "הצלמים"]

theorem chapter3 (n : Nat) :
    (closing3.take 2 = ["הדרן", "עלך"] ∧
     heading closing3 = ["כל", "הצלמים"] ∧
     heading closing3 = (opening3.drop 1).take 2) ∧
    (chapterAt lengths n = some 3 ↔ 1129 < n ∧ n ≤ 1439) := by
  exact ⟨by decide, bounds lengths 2 1129 1439 n (by decide) (by decide)⟩

/-- Avodah Zarah 49b:18 through 61b:16. Rabbi Yishmael. -/
def opening4 : List String := ["מתני׳", "רבי", "ישמעאל", "אומר", "שלש", "אבנים", "זו", "בצד", "זו"]
def closing4 : List String := ["הדרן", "עלך", "רבי", "ישמעאל"]

theorem chapter4 (n : Nat) :
    (closing4.take 2 = ["הדרן", "עלך"] ∧
     heading closing4 = ["רבי", "ישמעאל"] ∧
     heading closing4 = (opening4.drop 1).take 2 ∧
     (heading closing4 |>.drop 0).take 2 = nameForm «rabbi-yishmael-b-elisha») ∧
    (chapterAt lengths n = some 4 ↔ 1439 < n ∧ n ≤ 1754) := by
  exact ⟨by decide, bounds lengths 3 1439 1754 n (by decide) (by decide)⟩

/-- Avodah Zarah 62a:1 through 76b:5. One who hires a worker. -/
def opening5 : List String := ["מתני׳", "השוכר", "את", "הפועל", "לעשות", "עמו", "ביין", "נסך", "שכרו"]
def closing5 : List String := ["הדרן", "עלך", "השוכר", "את", "הפועל", "וסליקא", "לה", "מסכת", "עבודה", "זרה"]

theorem chapter5 (n : Nat) :
    (closing5.take 2 = ["הדרן", "עלך"] ∧
     heading closing5 = ["השוכר", "את", "הפועל"] ∧
     heading closing5 = (opening5.drop 1).take 3 ∧
     closing5.drop 5 = ["וסליקא", "לה", "מסכת", "עבודה", "זרה"]) ∧
    (chapterAt lengths n = some 5 ↔ 1754 < n ∧ n ≤ 2131) := by
  exact ⟨by decide, bounds lengths 4 1754 2131 n (by decide) (by decide)⟩

end Talmud.ChapterEndingsAvodahZarah
