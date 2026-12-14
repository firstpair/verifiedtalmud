import VerifiedTalmud.Catalog

/-!
SOURCE: Bekhorot 53b:17. Rabbi Ami transmits separate requirements for different kinds with alternative attributions.
MODEL: Model two distinct kinds with independent quotas. Consider whether meeting the total amount permits shortage in either kind when cross-allocation is invalid.
-/
namespace Talmud.KindBoundAllocation
open Catalog

def test (v : Person) (a b x y : Nat) := v=«rabbi-ammi» ∧ (a≤x ∧ b≤y)

theorem criterion (a b x y : Nat) (h : a+b=x+y) :
    test «rabbi-ammi» a b x y ↔ a=x ∧ b=y := by
  simp [test] at * <;> grind

theorem boundary (a b x y k : Nat) (h : test «rabbi-ammi» a b x y) :
    test «rabbi-ammi» a b (x+k) (y-k) ↔ k≤y-b ∨ b=0 := by
  simp [test] at * <;> grind

end Talmud.KindBoundAllocation
