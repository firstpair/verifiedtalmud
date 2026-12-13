import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 4a:2-3. Rav Ashi identifies an independent incentive problem and illustrates potential daily charges of a hundred maneh.
MODEL: Repeat the hypothetical amount at a constant rate to test its scale, not the probability of any conduct.
-/
namespace Talmud.HundredManeh
open Catalog

def test (v : Person) (days : Nat) := if v=«rav-ashi» then 100*days else 0

theorem budget (d b : Nat) :
    test «rav-ashi» d≤b ↔ d≤b/100 := by
  simp [test] at * <;> omega

theorem first (b : Nat) :
    test «rav-ashi» (b/100)≤b ∧ b<test «rav-ashi» (b/100+1) := by
  simp [test] at * <;> omega

end Talmud.HundredManeh
