import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shevuot 1:6:8. Eleazar ben Azariah assigns a half to repentance together with the Day and a half to afflictions in the specified severe class.
MODEL: Represent the two reported contributions by equal shares. This uses the Jerusalem formulation alone.
-/
namespace Talmud.AtonementHalves
open Catalog

def test (v : Person) (repent day trials : Prop) (first second : Nat) := v=«rabbi-elazar-b-azaryah» ∧ ((repent ∧ day ∧ first=1) ∨ (¬(repent ∧ day) ∧ first=0)) ∧ ((trials ∧ second=1) ∨ (¬trials ∧ second=0))

theorem criterion (r d t : Prop) (a b : Nat) (h : test «rabbi-elazar-b-azaryah» r d t a b) :
    a+b=2 ↔ r ∧ d ∧ t := by
  simp [test] at * <;> grind

theorem boundary (r d t : Prop) (a b : Nat) (h : test «rabbi-elazar-b-azaryah» r d t a b) :
    a+b=1 ↔ ¬((r ∧ d) ↔ t) := by
  simp [test] at * <;> grind

end Talmud.AtonementHalves
