import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 39a:3. Shmuel’s six months are taken as an exact interval in the argument.
MODEL: Use elapsed whole months in a half-open legal status interval, without medical claims.
-/
namespace Talmud.SixMonthSpan
open Catalog

def test (v : Person) (start event : Nat) := v=«shmuel-(amora)» ∧ start≤event ∧ event<start+6

theorem bound (s a b : Nat) (h : test «shmuel-(amora)» s a) (k : test «shmuel-(amora)» s b) :
    b-a≤5 ∧ a-b≤5 := by
  simp [test] at * <;> omega

theorem residual (s a k : Nat) (h : test «shmuel-(amora)» s a) :
    test «shmuel-(amora)» s (a+k) ↔ k<6-(a-s) := by
  simp [test] at * <;> omega

end Talmud.SixMonthSpan
