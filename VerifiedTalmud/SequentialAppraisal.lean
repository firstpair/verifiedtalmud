import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 85b:12-14. Rava’s unresolved alternatives differ over earlier pain and humiliation awards.
MODEL: Hold the aggregate valuation fixed. Compare adding these two categories with a single global payment.
-/
namespace Talmud.SequentialAppraisal
open Catalog

def test (v : Person) (separate : Bool) (base pain shame : Nat) := base+(if v=«rava» ∧ separate then pain+shame else 0)

theorem tie (b p s : Nat) :
    test «rava» true b p s=test «rava» false b p s ↔ p=0 ∧ s=0 := by
  simp [test] at * <;> omega

theorem bound (b p s n : Nat) :
    test «rava» true b p s≤test «rava» false b p s+n ↔ p+s≤n := by
  simp [test] at * <;> omega

end Talmud.SequentialAppraisal
