import VerifiedTalmud.Catalog

/-!
SOURCE: Makkot 8a:2-3. Rav Pappa places the first date case within the dispute, while the second adds an intermediary and falls outside Rabbi’s liability case.
MODEL: Classify only the two described chains by zero or one extra intermediary. The second branch records the explicit indirect exemption.
-/
namespace Talmud.InterveningCausalStage
open Catalog

def test (v : Person) (n : Nat) := v=«rav-pappa» ∧ n=0 ∨ v=«rabi» ∧ n=1

theorem criterion (n : Nat) :
    (test «rav-pappa» n ∨ test «rabi» n) ∧ ¬(test «rav-pappa» n ∧ test «rabi» n) ↔ n≤1 := by
  simp [test,«rav-pappa»,«rabi»] at * <;> grind

theorem boundary (n m : Nat) (h : test «rav-pappa» n) :
    test «rabi» (n+m) ↔ m=1 := by
  simp [test,«rav-pappa»,«rabi»] at * <;> grind

end Talmud.InterveningCausalStage
