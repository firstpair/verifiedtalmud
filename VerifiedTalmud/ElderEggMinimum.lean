import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Orlah 2:3:1. Shammai the Elder personally gives an egg-volume minimum in the student’s report, distinct from the school attribution.
MODEL: Fix an effective admixture. Measure volume in subunits with a positive egg standard and treat reaching it as passing a necessary size test only.
-/
namespace Talmud.ElderEggMinimum
open Catalog

def test (v : Person) (x e : Nat) := v=«shammai» ∧ (0<e ∧ e≤x)

theorem criterion (x e y : Nat) (h : ¬test «shammai» x e) (q : 0<e) :
    test «shammai» (x+y) e ↔ 0<e-x ∧ e-x≤y := by
  simp [test] at * <;> omega

theorem boundary (x e y : Nat) (h : test «shammai» (x+y) e) (q : ¬test «shammai» x e) (r : ¬test «shammai» y e) :
    0<x ∧ 0<y ∧ x+y<2*e := by
  simp [test] at * <;> omega

end Talmud.ElderEggMinimum
