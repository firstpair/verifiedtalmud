import VerifiedTalmud.Catalog
/-! 48a:1. The numbers are the heights of the new moon in oxgoads that each witness reports. Readings that differ by one, two and three, are valid. Readings that differ by two, three and five, are void, though each witness may join other testimony. -/
namespace Talmud.OxgoadsForTheNewMoonWitnesses
open Catalog

def words : List String := ["אחד", "אומר", "גבוה", "ב'", "מרדעות", "ואחד", "אומר", "שלש", "עדותן", "קיימת", "אחד", "אומר", "ג'", "ואחד", "אומר", "ה'", "עדותן", "בטלה", "ומצטרפין", "לעדות", "אחרת"]

abbrev consistent (a b : Nat) : Bool := a ≤ b + 1 && b ≤ a + 1

theorem textualCase  :
    ((words.drop 5).take 5 = ["ואחד", "אומר", "שלש", "עדותן", "קיימת"]) ∧
    (consistent 2 3 = true ∧ consistent 3 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 16).take 5 = ["עדותן", "בטלה", "ומצטרפין", "לעדות", "אחרת"]) ∧
    (consistent 3 5 = false ∧ consistent 5 3 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OxgoadsForTheNewMoonWitnesses
