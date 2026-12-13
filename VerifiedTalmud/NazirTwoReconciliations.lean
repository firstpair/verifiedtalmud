import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Nazir 9:2:11. Rabbi Yohanan distinguishes locations and the alternative reported in Rabbi Yudan’s name separates impurity from shaving.
MODEL: Test explanatory routes for apparently conflicting cases. Let d denote different positions, i a finding of impurity and s a requirement to shave in the disputed case. Model the alternative as a possibility only.
-/
namespace Talmud.NazirTwoReconciliations
open Catalog

def test (v : Person) (d i s : Prop) := (v=«rabbi-yochanan-b-napacha» ∧ d) ∨ (v=«rabbi-yudan» ∧ i ∧ ¬s)

theorem criterion (d i s : Prop) :
    test «rabbi-yudan» d i s ∧ ¬test «rabbi-yochanan-b-napacha» d i s ↔ ¬d ∧ i ∧ ¬s := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-yudan»] at * <;> grind

theorem boundary (d i s : Prop) :
    ¬test «rabbi-yochanan-b-napacha» d i s ∧ ¬test «rabbi-yudan» d i s ↔ ¬d ∧ (¬i ∨ s) := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-yudan»] at * <;> grind

end Talmud.NazirTwoReconciliations
