import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 10a:2. Rava explains Rabbi Judah HaNasi’s answer by distinguishing a single example from realization under both formulations.
MODEL: Represent the two requested examples by feasibility flags, without identifying the underlying genealogies.
-/
namespace Talmud.DualInstantiation
open Catalog

def test (v : Person) (authority : Person) (first second : Prop) := v=«rava» ∧ authority=«rabi» ∧ (first ∨ second) ∧ ¬(first ∧ second)

theorem exclusion (a b : Prop) (h : test «rava» «rabi» a b) :
    a ↔ ¬b := by
  simp [test,«rava»,«rabi»] at * <;> grind

theorem symmetry (a b : Prop) :
    test «rava» «rabi» a b ↔ test «rava» «rabi» b a := by
  simp [test,«rava»,«rabi»] at * <;> grind

end Talmud.DualInstantiation
