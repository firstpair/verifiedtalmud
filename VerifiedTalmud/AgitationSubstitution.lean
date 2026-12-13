import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 11b:3-6. Rabbi Judah’s restrictions are reconciled by distinguishing fatal loss from discomfort and confusable bread from distinct combs.
MODEL: Test the two explanations for a preventive restriction. Treat agitation as a response to fatal loss but not mere discomfort and take confusion as an independent ground in these examples.
-/
namespace Talmud.AgitationSubstitution
open Catalog

def test (v : Person) (d a c p : Prop) := v=«rabbi-yehudah-b-ilai» ∧ ((a ↔ d) ∧ (p ↔ a ∨ c))

theorem criterion (d a c p : Prop) (h : test «rabbi-yehudah-b-ilai» d a c p) :
    (p ↔ d ∨ c) ∧ (¬p → ¬a) := by
  simp [test] at * <;> grind

theorem boundary (d a c p : Prop) (h : test «rabbi-yehudah-b-ilai» d a c p) (q : ¬d) :
    test «rabbi-yehudah-b-ilai» d a (¬c) (¬p) ∧ ¬test «rabbi-yehudah-b-ilai» d a (¬c) p := by
  simp [test] at * <;> grind

end Talmud.AgitationSubstitution
