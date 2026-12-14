import VerifiedTalmud.Catalog

/-!
SOURCE: Taanit 30a:8. Rabbi Meir’s abstention contrasts with the Sages’ half portions on the eve of the ninth of Av.
MODEL: Test either meat or wine. Allowances are maxima. A selector compares the Sages’ half-serving illustration with Rabbi Meir’s rule. Assume no second dish.
-/
namespace Talmud.ReducedMourningPortion
open Catalog

def test (v : Person) (r : Prop) (h a : Nat) := v=«rabbi-meir» ∧ (((r ∧ 2*a≤h) ∨ (¬r ∧ a=0)))

theorem criterion (h a : Nat) :
    test «rabbi-meir» True h a ∧ ¬test «rabbi-meir» False h a ↔ 0<a ∧ a≤h/2 := by
  simp [test] at * <;> omega

theorem boundary (h : Nat) :
    (test «rabbi-meir» True h 1 ↔ test «rabbi-meir» False h 1) ↔ h<2 := by
  simp [test] at * <;> grind

end Talmud.ReducedMourningPortion
