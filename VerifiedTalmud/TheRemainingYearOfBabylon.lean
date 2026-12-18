import VerifiedTalmud.Catalog
import VerifiedTalmud.RoyalYears
/-! 12a:1. Use the preceding model of nominal years in equal units. Assume a positive year length. Darius completes the reckoning in the baraita. No independent chronology is asserted. In the case of one full year outstanding, compare any proposed addition with that year. The preceding account explains how partial regnal years could leave such a deficit. -/
namespace Talmud.TheRemainingYearOfBabylon
open Catalog

def words : List String := ["תניא", "נמי", "הכי", "ועוד", "שנה", "אחרת", "לבבל", "ועמד", "דריוש", "והשלימה"]

abbrev elapsed1678 (unit loss : Nat) := 70*unit-loss

def inPassage (p : Person) : Bool :=
  if p = «darius» then decide ((words.drop 8).take 1 = ["דריוש"]) else
  false

theorem textualCase (u loss : Nat) :
    (inPassage «darius» = true ∧
     (words.drop 3).take 7 = ["ועוד", "שנה", "אחרת", "לבבל", "ועמד", "דריוש", "והשלימה"]) ∧
    (0 < u → (elapsed1678 u loss + u = 70*u ↔ loss = u)) := by
  refine ⟨by decide, ?_⟩
  unfold elapsed1678; omega

theorem consequence (u a : Nat) :
    (inPassage «darius» = true ∧
     (words.drop 0).take 3 = ["תניא", "נמי", "הכי"] ∧
     (words.drop 4).take 3 = ["שנה", "אחרת", "לבבל"]) ∧
    (elapsed1678 u u + a < 70*u ↔ a < u) := by
  refine ⟨by decide, ?_⟩
  unfold elapsed1678; omega

end Talmud.TheRemainingYearOfBabylon
