import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 82a:4-6. Mar bar Rav Ashi distinguishes postponement by someone who can convey now from a proposed division before authority exists.
MODEL: Compare the present-power prerequisite alone for a thirty-day delay.
-/
namespace Talmud.PresentPower
open Catalog

def test (v : Person) (powerDay start : Nat) := v=«mar-b-rav-ashi» ∧ powerDay≤start

theorem mistake (p s : Nat) :
    (test «mar-b-rav-ashi» p (s+30) ∧ ¬test «mar-b-rav-ashi» p s) ↔ s<p ∧ p≤s+30 := by
  simp [test] at * <;> omega

theorem wait (p s k : Nat) :
    test «mar-b-rav-ashi» p (s+k) ↔ p-s≤k := by
  simp [test] at * <;> omega

end Talmud.PresentPower
