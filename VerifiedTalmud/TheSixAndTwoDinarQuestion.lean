import VerifiedTalmud.Catalog
/-! 141a:8. Sum the stated amounts in dinars and compare them by multiplication. This does not supply the missing stipulation asked for by the Gemara. Solve the simultaneous constraints over nonnegative whole dinars. The legal explanation remains separate. -/
namespace Talmud.TheSixAndTwoDinarQuestion
open Catalog

def words : List String := ["אלא", "הא", "דתניא", "ילדה", "זכר", "ונקבה", "הזכר", "נוטל", "ששה", "דינרין", "והנקבה", "נוטלת", "שני", "דינרין", "במאי"]

abbrev split74 (son daughter : Nat) := son + daughter = 8 ∧ son = 3 * daughter

theorem textualCase  :
    ((words.drop 3).take 11 = ["ילדה", "זכר", "ונקבה", "הזכר", "נוטל", "ששה", "דינרין", "והנקבה", "נוטלת", "שני", "דינרין"]) ∧
    (split74 6 2 ∧ words.getLast? = some "במאי") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s d : Nat) :
    ((words.drop 6).take 9 = ["הזכר", "נוטל", "ששה", "דינרין", "והנקבה", "נוטלת", "שני", "דינרין", "במאי"]) ∧
    (split74 s d ↔ s = 6 ∧ d = 2) := by
  refine ⟨by decide, ?_⟩
  unfold split74
  omega

end Talmud.TheSixAndTwoDinarQuestion
