import VerifiedTalmud.Catalog

/-!
SOURCE: Sukkah 35a:5. Rabbi Abbahu and Ben Azzai offer independent descriptions in identifying the fruit.
MODEL: Let d be remaining on the tree across years and r growing with every water source. Test the clues without supposing that either uniquely identifies a species outside the passage.
-/
namespace Talmud.CitrusIdentificationTests
open Catalog

def test (v : Person) (d r : Prop) := v=«rabbi-abahu» ∧ d ∨ v=«shimon-b-azzai» ∧ r

theorem criterion (d r : Prop) :
    (test «rabbi-abahu» d r ↔ test «shimon-b-azzai» d r) ↔ (d ↔ r) := by
  simp [test,«rabbi-abahu»,«shimon-b-azzai»] at * <;> grind

theorem boundary (d r x y : Prop) :
    test «rabbi-abahu» d r ∧ ¬test «rabbi-abahu» x y ∧ test «shimon-b-azzai» x y ∧ ¬test «shimon-b-azzai» d r ↔ d ∧ ¬r ∧ ¬x ∧ y := by
  simp [test,«rabbi-abahu»,«shimon-b-azzai»] at * <;> grind

end Talmud.CitrusIdentificationTests
