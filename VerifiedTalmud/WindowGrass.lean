import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 20a:4. Rabba invokes a ruined wall. Rav Pappa can also explain growth away from the window on a settled wall.
MODEL: Compare supplied explanations. Read beyond three as strict and measure distance in whole handbreadths.
-/
namespace Talmud.WindowGrass
open Catalog

def test (v : Person) (ruin : Prop) (distance : Nat) := ruin ∨ (v=«rav-pappa» ∧ 3<distance)

theorem gap (r : Prop) (d : Nat) :
    (test «rav-pappa» r d ∧ ¬test «rabbah-b-nachmani» r d) ↔ ¬r ∧ 4≤d := by
  simp [test,«rabbah-b-nachmani»,«rav-pappa»] at * <;> grind

theorem edge (r : Prop) (d : Nat) :
    (test «rav-pappa» r (d+1) ∧ ¬test «rav-pappa» r d) ↔ ¬r ∧ d=3 := by
  simp [test] at * <;> grind

end Talmud.WindowGrass
