import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 22a:4-11. Rav Huna distinguishes a full reset from the loss of one day for an admixture.
MODEL: Count accrued days at risk including the current day, bounded by seven.
-/
namespace Talmud.NegationCost
open Catalog

def test (v : Person) (mixed : Bool) (days : Nat) := if v=«rav-huna» ∧ mixed then days-1 else 0

theorem agree (d : Nat) :
    test «rav-huna» true d=test «rav-huna» false d ↔ d≤1 := by
  simp [test] at * <;> omega

theorem maximum (d : Nat) (h : d≤7) :
    test «rav-huna» true d≤6 ∧ (test «rav-huna» true d=6 ↔ d=7) := by
  simp [test] at * <;> omega

end Talmud.NegationCost
