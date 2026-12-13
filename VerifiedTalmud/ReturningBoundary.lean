import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 68b:6-7. Rav Naḥman bar Yitzḥak identifies the marginal location as the point of returning the hoof.
MODEL: Partition into interior, boundary and protruding portions. Model permitted amounts on this reading only.
-/
namespace Talmud.ReturningBoundary
open Catalog

def test (v : Person) (inside edge outside amount : Nat) (back : Prop) := v=«rav-nahman-b-yitzhak» ∧ amount≤inside+edge+outside ∧ ((back ∧ amount=inside+edge) ∨ (¬back ∧ amount=inside))

theorem criterion (i e o a b : Nat) (h : test «rav-nahman-b-yitzhak» i e o a True) (k : test «rav-nahman-b-yitzhak» i e o b False) :
    a=b+e ∧ (b<a ↔ e>0) := by
  simp [test] at * <;> grind

theorem boundary (i e o a : Nat) (h : test «rav-nahman-b-yitzhak» i e o a True) :
    a<i+e+o ↔ o>0 := by
  simp [test] at * <;> grind

end Talmud.ReturningBoundary
