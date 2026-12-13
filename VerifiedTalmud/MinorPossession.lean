import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 17b:9. Rav Huna excludes acquisition of a presumption against a minor, illustrated by two years followed by one.
MODEL: Test only whether the three-year period has already accrued before the minor’s interval. No post-majority clock is modeled.
-/
namespace Talmud.MinorPossession
open Catalog

def test (v : Person) (prior : Nat) := v=«rav-huna» ∧ 3≤prior

theorem spurious (a b : Nat) :
    (3≤a+b ∧ ¬test «rav-huna» a) ↔ a≤2 ∧ 3-a≤b := by
  simp [test] at * <;> omega

theorem sourceCase (a : Nat) :
    3≤a+1 ∧ ¬test «rav-huna» a ↔ a=2 := by
  simp [test] at * <;> omega

end Talmud.MinorPossession
