import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 31a:6-8. Rabbi Ami’s award is understood as combining testimony to monetary values.
MODEL: Take the wine value no greater than oil and the award as the largest common lower bound. This does not combine contradictory identifications of the barrel.
-/
namespace Talmud.BarrelValueAgreement
open Catalog

def test (v : Person) (w o x : Nat) := v=«rabbi-ammi» ∧ (w≤o ∧ x≤w ∧ x≤o ∧ (x=w ∨ x=o))

theorem criterion (w o x : Nat) (q : test «rabbi-ammi» w o x) :
    x=w ∧ o-x=o-w := by
  simp [test] at * <;> grind

theorem boundary (w o x y : Nat) (h : test «rabbi-ammi» w o x) (k : x<y) (q : y≤o) :
    w<y ∧ ¬test «rabbi-ammi» w o y := by
  simp [test] at * <;> grind

end Talmud.BarrelValueAgreement
