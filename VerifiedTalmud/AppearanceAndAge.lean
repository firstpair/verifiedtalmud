import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 28a:1. Eleazar ben Azariah is eighteen yet speaks of being like a seventy-year-old. The narrative points to his white hair.
MODEL: Contrast eligibility under a hypothetical threshold by apparent and actual age. The narrative imposes no such office requirement.
-/
namespace Talmud.AppearanceAndAge
open Catalog

def test (v : Person) (appearance : Prop) (minimum : Nat) := v=«rabbi-elazar-b-azaryah» ∧ (appearance ∧ minimum≤70 ∨ ¬appearance ∧ minimum≤18)

theorem criterion (m : Nat) :
    test «rabbi-elazar-b-azaryah» True m ∧ ¬test «rabbi-elazar-b-azaryah» False m ↔ 18<m ∧ m≤70 := by
  simp [test] at * <;> grind

theorem boundary (m : Nat) :
    test «rabbi-elazar-b-azaryah» False m ↔ test «rabbi-elazar-b-azaryah» True (m+52) := by
  simp [test] at * <;> grind

end Talmud.AppearanceAndAge
