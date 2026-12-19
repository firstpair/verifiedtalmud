import VerifiedTalmud.ChapterConcordance

/-!
Chapter boundaries in Yoma, in reading order. The first and last
quotations in each entry come from separate source addresses. Numbering
starts at the first paragraph of this tractate, including each closing.
Only the closing is the subject of the entry. The opening is a witness.
-/
namespace Talmud.ChapterEndingsYoma
open Catalog ChapterConcordance

def lengths : List Nat := [436, 185, 241, 234, 396, 185, 180, 414]

/-- Yoma 2a:1 through 21b:15. Seven days. -/
def opening1 : List String := ["מתני׳", "שבעת", "ימים", "קודם", "יום", "הכפורים", "מפרישין", "כהן", "גדול"]
def closing1 : List String := ["הדרן", "עלך", "שבעת", "ימים"]

theorem chapter1 (n : Nat) :
    (closing1.take 2 = ["הדרן", "עלך"] ∧
     heading closing1 = ["שבעת", "ימים"] ∧
     heading closing1 = (opening1.drop 1).take 2) ∧
    (chapterAt lengths n = some 1 ↔ 0 < n ∧ n ≤ 436) := by
  exact ⟨by decide, bounds lengths 0 0 436 n (by decide) (by decide)⟩

/-- Yoma 22a:1 through 28a:9. At first. -/
def opening2 : List String := ["מתני׳", "בראשונה", "כל", "מי", "שרוצה", "לתרום", "את", "המזבח", "תורם"]
def closing2 : List String := ["הדרן", "עלך", "בראשונה"]

theorem chapter2 (n : Nat) :
    (closing2.take 2 = ["הדרן", "עלך"] ∧
     heading closing2 = ["בראשונה"] ∧
     heading closing2 = (opening2.drop 1).take 1) ∧
    (chapterAt lengths n = some 2 ↔ 436 < n ∧ n ≤ 621) := by
  exact ⟨by decide, bounds lengths 1 436 621 n (by decide) (by decide)⟩

/-- Yoma 28a:10 through 39a:5. The supervisor said to them. -/
def opening3 : List String := ["מתני׳", "אמר", "להם", "הממונה", "צאו", "וראו", "אם", "הגיע", "זמן"]
def closing3 : List String := ["הדרן", "עלך", "אמר", "להם", "הממונה"]

theorem chapter3 (n : Nat) :
    (closing3.take 2 = ["הדרן", "עלך"] ∧
     heading closing3 = ["אמר", "להם", "הממונה"] ∧
     heading closing3 = (opening3.drop 1).take 3) ∧
    (chapterAt lengths n = some 3 ↔ 621 < n ∧ n ≤ 862) := by
  exact ⟨by decide, bounds lengths 2 621 862 n (by decide) (by decide)⟩

/-- Yoma 39a:6 through 46b:11. He drew lots from the box. -/
def opening4 : List String := ["מתני׳", "טרף", "בקלפי", "והעלה", "שני", "גורלות", "אחד", "כתוב", "עליו"]
def closing4 : List String := ["הדרן", "עלך", "טרף", "בקלפי"]

theorem chapter4 (n : Nat) :
    (closing4.take 2 = ["הדרן", "עלך"] ∧
     heading closing4 = ["טרף", "בקלפי"] ∧
     heading closing4 = (opening4.drop 1).take 2) ∧
    (chapterAt lengths n = some 4 ↔ 862 < n ∧ n ≤ 1096) := by
  exact ⟨by decide, bounds lengths 3 862 1096 n (by decide) (by decide)⟩

/-- Yoma 47a:1 through 62a:7. They brought out for him. -/
def opening5 : List String := ["מתני׳", "הוציאו", "לו", "את", "הכף", "ואת", "המחתה", "חפן", "מלא"]
def closing5 : List String := ["הדרן", "עלך", "הוציאו", "לו"]

theorem chapter5 (n : Nat) :
    (closing5.take 2 = ["הדרן", "עלך"] ∧
     heading closing5 = ["הוציאו", "לו"] ∧
     heading closing5 = (opening5.drop 1).take 2) ∧
    (chapterAt lengths n = some 5 ↔ 1096 < n ∧ n ≤ 1492) := by
  exact ⟨by decide, bounds lengths 4 1096 1492 n (by decide) (by decide)⟩

/-- Yoma 62a:8 through 68b:11. Two goats. -/
def opening6 : List String := ["מתני׳", "שני", "שעירי", "יום", "הכפורים", "מצותן", "שיהיו", "שניהן", "שוין"]
def closing6 : List String := ["הדרן", "עלך", "שני", "שעירי"]

theorem chapter6 (n : Nat) :
    (closing6.take 2 = ["הדרן", "עלך"] ∧
     heading closing6 = ["שני", "שעירי"] ∧
     heading closing6 = (opening6.drop 1).take 2) ∧
    (chapterAt lengths n = some 6 ↔ 1492 < n ∧ n ≤ 1677) := by
  exact ⟨by decide, bounds lengths 5 1492 1677 n (by decide) (by decide)⟩

/-- Yoma 68b:12 through 73b:12. The high priest came. -/
def opening7 : List String := ["מתני׳", "בא", "לו", "כהן", "גדול", "לקרות", "אם", "רצה", "לקרות"]
def closing7 : List String := ["הדרן", "עלך", "בא", "לו", "כהן", "גדול"]

theorem chapter7 (n : Nat) :
    (closing7.take 2 = ["הדרן", "עלך"] ∧
     heading closing7 = ["בא", "לו", "כהן", "גדול"] ∧
     heading closing7 = (opening7.drop 1).take 4) ∧
    (chapterAt lengths n = some 7 ↔ 1677 < n ∧ n ≤ 1857) := by
  exact ⟨by decide, bounds lengths 6 1677 1857 n (by decide) (by decide)⟩

/-- Yoma 73b:13 through 88a:12. The Day of Atonement. -/
def opening8 : List String := ["מתני׳", "יום", "הכפורים", "אסור", "באכילה", "ובשתיה", "וברחיצה", "ובסיכה", "ובנעילת"]
def closing8 : List String := ["הדרן", "עלך", "יום", "הכפורים", "וסליקא", "לה", "מסכת", "יומא"]

theorem chapter8 (n : Nat) :
    (closing8.take 2 = ["הדרן", "עלך"] ∧
     heading closing8 = ["יום", "הכפורים"] ∧
     heading closing8 = (opening8.drop 1).take 2 ∧
     closing8.drop 4 = ["וסליקא", "לה", "מסכת", "יומא"]) ∧
    (chapterAt lengths n = some 8 ↔ 1857 < n ∧ n ≤ 2271) := by
  exact ⟨by decide, bounds lengths 7 1857 2271 n (by decide) (by decide)⟩

end Talmud.ChapterEndingsYoma
