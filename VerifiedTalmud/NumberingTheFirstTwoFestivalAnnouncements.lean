import VerifiedTalmud.Catalog
/-! 28a:23–24. Restrict attention to the three pilgrimage festivals in the baraita. None denotes an announcement without an ordinal. The stated concern is confusion with the second festival. The question about the second remains pending. -/
namespace Talmud.NumberingTheFirstTwoFestivalAnnouncements
open Catalog

def paragraph23 : List String := ["ת\"ר", "רגל", "ראשון", "אומר", "רגל", "ראשון", "רגל", "שני", "אומר", "רגל", "שני", "רגל", "שלישי", "אומר", "סתם"]
def paragraph24 : List String := ["ואמאי", "לימא", "רגל", "שלישי", "דלא", "אתי", "לאחלופי", "בשני", "שני", "נמי"]

def words : List String := paragraph23 ++ paragraph24
abbrev announce (n : Nat) : Option Nat := if n = 3 then none else some n

theorem textualCase  :
    ((words.drop 1).take 5 = ["רגל", "ראשון", "אומר", "רגל", "ראשון"] ∧
     (words.drop 6).take 5 = ["רגל", "שני", "אומר", "רגל", "שני"] ∧
     (words.drop 11).take 4 = ["רגל", "שלישי", "אומר", "סתם"]) ∧
    (announce 1 = some 1 ∧ announce 2 = some 2 ∧ announce 3 = none) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    ((words.drop 15).take 8 = ["ואמאי", "לימא", "רגל", "שלישי", "דלא", "אתי", "לאחלופי", "בשני"]) ∧
    (1 ≤ n → n ≤ 3 → (announce n ≠ some n ↔ n = 3)) := by
  refine ⟨by decide, ?_⟩
  unfold announce; split <;> simp_all

end Talmud.NumberingTheFirstTwoFestivalAnnouncements
