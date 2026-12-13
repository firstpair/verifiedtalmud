import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Chagigah 1:2:3. Joshua ben Levi allows even market meat for rejoicing while Eleazar invokes the analogy to peace offerings.
MODEL: Restrict to these two asserted sources of meat and compare this requirement only.
-/
namespace Talmud.FestivalJoyGrounds
open Catalog

def test (v : Person) (market peace : Prop) := v=«rabbi-yehoshua-b-levi» ∧ (market ∨ peace) ∨ v=«rabbi-elazar-b-pedat» ∧ peace

theorem criterion (m p : Prop) :
    test «rabbi-yehoshua-b-levi» m p ∧ ¬test «rabbi-elazar-b-pedat» m p ↔ m ∧ ¬p := by
  simp [test,«rabbi-yehoshua-b-levi»,«rabbi-elazar-b-pedat»] at * <;> grind

theorem boundary (m p : Prop) :
    test «rabbi-elazar-b-pedat» m p ↔ test «rabbi-yehoshua-b-levi» False p ∧ test «rabbi-yehoshua-b-levi» m p := by
  simp [test,«rabbi-yehoshua-b-levi»,«rabbi-elazar-b-pedat»] at * <;> grind

end Talmud.FestivalJoyGrounds
