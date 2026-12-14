import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Pesachim 3:4:4. Rabban Gamliel permits simultaneous kneading followed by successive use of one oven.
MODEL: Assume simultaneous readiness, equal positive baking times and immediate changeovers. Measure the wait before baking for the second and third batches.
-/
namespace Talmud.SharedOvenWait
open Catalog

def test (v : Person) (t x y : Nat) := v=«rabban-gamliel» ∧ (0<t ∧ x=t ∧ y=x+t)

theorem criterion (t x y k : Nat) (h : test «rabban-gamliel» t x y) :
    x≤k ∧ y≤k ↔ 2*t≤k := by
  simp [test] at * <;> grind

theorem boundary (t x y k : Nat) (h : test «rabban-gamliel» t x y) :
    x≤k ∧ k<y ↔ k/2<t ∧ t≤k := by
  simp [test] at * <;> omega

end Talmud.SharedOvenWait
