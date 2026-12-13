import VerifiedTalmud.Catalog

/-!
SOURCE: Arakhin 5a:17-19. Rabbi Meir substitutes assessment for unavailable statutory valuation in the infant case. Rav’s utensil ruling is compared.
MODEL: Use nonnegative market assessments for independent pledges, versus the zero effect alternative.
-/
namespace Talmud.UnavailableValuation
open Catalog

def test (v : Person) (first second : Nat) := if v=«rabbi-meir» then first+second else 0

theorem collapse (a b : Nat) :
    test «rabbi-meir» a b=0 ↔ a=0 ∧ b=0 := by
  simp [test] at * <;> omega

theorem redistribution (a b n : Nat) :
    test «rabbi-meir» (a-n) (b+n)=test «rabbi-meir» a b ↔ n≤a := by
  simp [test] at * <;> omega

end Talmud.UnavailableValuation
