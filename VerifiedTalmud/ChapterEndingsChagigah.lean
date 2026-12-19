import VerifiedTalmud.ChapterConcordance

/-!
Chapter boundaries in Chagigah, in reading order. The first and last
quotations in each entry come from separate source addresses. Numbering
starts at the first paragraph of this tractate, including each closing.
Only the closing is the subject of the entry. The opening is a witness.
-/
namespace Talmud.ChapterEndingsChagigah
open Catalog ChapterConcordance

def lengths : List Nat := [293, 272, 170]

/-- Chagigah 2a:1 through 11b:5. All are obligated. -/
def opening1 : List String := ["מתני׳", "הכל", "חייבין", "בראייה", "חוץ", "מחרש", "שוטה", "וקטן", "וטומטום"]
def closing1 : List String := ["הדרן", "עלך", "הכל", "חייבין:"]

theorem chapter1 (n : Nat) :
    (closing1.take 2 = ["הדרן", "עלך"] ∧
     heading closing1 = ["הכל", "חייבין"] ∧
     heading closing1 = (opening1.drop 1).take 2) ∧
    (chapterAt lengths n = some 1 ↔ 0 < n ∧ n ≤ 293) := by
  exact ⟨by decide, bounds lengths 0 0 293 n (by decide) (by decide)⟩

/-- Chagigah 11b:6 through 20b:6. One may not expound. -/
def opening2 : List String := ["מתני׳", "אין", "דורשין", "בעריות", "בשלשה", "ולא", "במעשה", "בראשית", "בשנים"]
def closing2 : List String := ["הדרן", "עלך", "אין", "דורשין:"]

theorem chapter2 (n : Nat) :
    (closing2.take 2 = ["הדרן", "עלך"] ∧
     heading closing2 = ["אין", "דורשין"] ∧
     heading closing2 = (opening2.drop 1).take 2) ∧
    (chapterAt lengths n = some 2 ↔ 293 < n ∧ n ≤ 565) := by
  exact ⟨by decide, bounds lengths 1 293 565 n (by decide) (by decide)⟩

/-- Chagigah 20b:7 through 27a:9. Greater stringency for sacred food. -/
def opening3 : List String := ["מתני׳", "חומר", "בקדש", "מבתרומה", "שמטבילין", "כלים", "בתוך", "כלים", "לתרומה"]
def closing3 : List String := ["הדרן", "עלך", "חומר", "בקודש", "וסליקא", "לה", "מסכת", "חגיגה"]

theorem chapter3 (n : Nat) :
    (closing3.take 2 = ["הדרן", "עלך"] ∧
     heading closing3 = ["חומר", "בקודש"] ∧
     (opening3.drop 1).take 2 = ["חומר", "בקדש"] ∧
     heading closing3 ≠ (opening3.drop 1).take 2 ∧
     closing3.drop 4 = ["וסליקא", "לה", "מסכת", "חגיגה"]) ∧
    (chapterAt lengths n = some 3 ↔ 565 < n ∧ n ≤ 735) := by
  exact ⟨by decide, bounds lengths 2 565 735 n (by decide) (by decide)⟩

end Talmud.ChapterEndingsChagigah
