import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Challah 1:1:26. Rabbi Avina invokes local custom before the standing-grain extension.
MODEL: Take a custom of working on detached produce to suffice for standing produce as reported. Do not assume the converse.
-/
namespace Talmud.StandingGrainCustom
open Catalog

def test (v : Person) (d s : Prop) := v=«rabbi-avina» ∧ ((d → s))

theorem criterion (d s : Prop) (p : test «rabbi-avina» d s) :
    (¬s → ¬d) ∧ (test «rabbi-avina» s d ↔ (s ↔ d)) := by
  simp [test] at * <;> grind

theorem boundary (d s : Prop) :
    test «rabbi-avina» d s ∧ ¬test «rabbi-avina» s d ↔ s ∧ ¬d := by
  simp [test] at * <;> grind

end Talmud.StandingGrainCustom
