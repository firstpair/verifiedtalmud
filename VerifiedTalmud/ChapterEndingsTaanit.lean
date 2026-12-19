import VerifiedTalmud.ChapterConcordance

/-!
Chapter boundaries in Taanit, in reading order. The first and last
quotations in each entry come from separate source addresses. Numbering
starts at the first paragraph of this tractate, including each closing.
Only the closing is the subject of the entry. The opening is a witness.
-/
namespace Talmud.ChapterEndingsTaanit
open Catalog ChapterConcordance

def lengths : List Nat := [391, 110, 235, 159]

/-- Taanit 2a:1 through 15a:3. From what time?. -/
def opening1 : List String := ["מתני׳", "מאימתי", "מזכירין", "גבורות", "גשמים", "רבי", "אליעזר", "אומר", "מיום"]
def closing1 : List String := ["הדרן", "עלך", "מאימתי"]

theorem chapter1 (n : Nat) :
    (closing1.take 2 = ["הדרן", "עלך"] ∧
     heading closing1 = ["מאימתי"] ∧
     heading closing1 = (opening1.drop 1).take 1) ∧
    (chapterAt lengths n = some 1 ↔ 0 < n ∧ n ≤ 391) := by
  exact ⟨by decide, bounds lengths 0 0 391 n (by decide) (by decide)⟩

/-- Taanit 15a:4 through 18b:13. What is the order of fasts?. -/
def opening2 : List String := ["מתני׳", "סדר", "תעניות", "כיצד", "מוציאין", "את", "התיבה", "לרחובה", "של"]
def closing2 : List String := ["הדרן", "עלך", "סדר", "תעניות", "כיצד"]

theorem chapter2 (n : Nat) :
    (closing2.take 2 = ["הדרן", "עלך"] ∧
     heading closing2 = ["סדר", "תעניות", "כיצד"] ∧
     heading closing2 = (opening2.drop 1).take 3) ∧
    (chapterAt lengths n = some 2 ↔ 391 < n ∧ n ≤ 501) := by
  exact ⟨by decide, bounds lengths 1 391 501 n (by decide) (by decide)⟩

/-- Taanit 18b:14 through 26a:2. The order of these fasts. -/
def opening3 : List String := ["מתני׳", "סדר", "תעניות", "אלו", "האמור", "ברביעה", "ראשונה", "אבל", "צמחים"]
def closing3 : List String := ["הדרן", "עלך", "סדר", "תעניות", "אלו"]

theorem chapter3 (n : Nat) :
    (closing3.take 2 = ["הדרן", "עלך"] ∧
     heading closing3 = ["סדר", "תעניות", "אלו"] ∧
     heading closing3 = (opening3.drop 1).take 3) ∧
    (chapterAt lengths n = some 3 ↔ 501 < n ∧ n ≤ 736) := by
  exact ⟨by decide, bounds lengths 2 501 736 n (by decide) (by decide)⟩

/-- Taanit 26a:3 through 31a:10. At three times. -/
def opening4 : List String := ["מתני׳", "בשלשה", "פרקים", "בשנה", "כהנים", "נושאין", "את", "כפיהן", "ארבע"]
def closing4 : List String := ["הדרן", "עלך", "בשלשה", "פרקים", "וסליקא", "לה", "מסכת", "תענית"]

theorem chapter4 (n : Nat) :
    (closing4.take 2 = ["הדרן", "עלך"] ∧
     heading closing4 = ["בשלשה", "פרקים"] ∧
     heading closing4 = (opening4.drop 1).take 2 ∧
     closing4.drop 4 = ["וסליקא", "לה", "מסכת", "תענית"]) ∧
    (chapterAt lengths n = some 4 ↔ 736 < n ∧ n ≤ 895) := by
  exact ⟨by decide, bounds lengths 3 736 895 n (by decide) (by decide)⟩

end Talmud.ChapterEndingsTaanit
