import VerifiedTalmud.Catalog
import VerifiedTalmud.ThreeEpochs
/-! 97b:1. Continue the school of Eliyahu’s three intervals at 97a:14. Use its zero-based count. The elapsed years are a variable, with no date inferred. Use only the arithmetic of the school’s stated interval. The calculation assigns no cause to the delay. -/
namespace Talmud.ElapsedYearsInTheThirdEpoch
open Catalog

def words : List String := ["ובעונותינו", "שרבו", "יצאו", "מהם", "מה", "שיצאו"]

abbrev era1716 := Talmud.ThreeEpochs.lastEra
abbrev elapsed1716 (y : Nat) := y - 4000
def inPassage (p : Person) : Bool := [«elijah»].contains p

theorem textualCase (n : Nat) :
    (inPassage «elijah» = true ∧
     (words.drop 2).take 4 = ["יצאו", "מהם", "מה", "שיצאו"]) ∧
    (era1716 (4000+n) ↔ n < 2000) := by
  refine ⟨by decide, ?_⟩
  unfold era1716 Talmud.ThreeEpochs.lastEra; omega

theorem consequence (y : Nat) :
    (inPassage «elijah» = true ∧
     (words.drop 0).take 6 = ["ובעונותינו", "שרבו", "יצאו", "מהם", "מה", "שיצאו"]) ∧
    (era1716 y → elapsed1716 y + (6000-y) = 2000) := by
  refine ⟨by decide, ?_⟩
  unfold era1716 Talmud.ThreeEpochs.lastEra elapsed1716; omega

end Talmud.ElapsedYearsInTheThirdEpoch
