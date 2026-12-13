import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 89a:3-6. Rabbi Akiva’s corrected half-log reading is followed by allocation of half to the scalded preparation.
MODEL: Units are twelfths of a log. Leave the relative shares of loaves and wafers open, with each positive.
-/
namespace Talmud.ThanksOilHalfAllocation
open Catalog

def test (v : Person) (x y r : Nat) := v=«rabbi-akiva» ∧ (x+y+r=6 ∧ x+y=r ∧ 0<x ∧ 0<y)

theorem criterion (x y r : Nat) (h : test «rabbi-akiva» x y r) :
    r=3 ∧ y<r ∧ x<r := by
  simp [test] at * <;> grind

theorem boundary (x y r : Nat) (h : test «rabbi-akiva» x y r) :
    (x=1 ∧ y=2) ∨ (x=2 ∧ y=1) := by
  simp [test] at * <;> grind

end Talmud.ThanksOilHalfAllocation
