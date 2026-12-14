import VerifiedTalmud.Catalog

namespace Talmud.HalfAssessmentOrigins
open Catalog
set_option autoImplicit false

def account (p : Person) (d b c : Nat) := 2*c=d ∧ ((p=«rav-pappa» ∧ b=d) ∨ (p=«rav-huna-b-r-yehoshua» ∧ b=0))

theorem midpoint (d a b c : Nat) (h : account «rav-pappa» d a c) (k : account «rav-huna-b-r-yehoshua» d b c) : a-c=c-b ∧ a+b=2*c := by
  have distinct : «rav-pappa» ≠ «rav-huna-b-r-yehoshua» := by decide
  unfold account at *
  grind

theorem test (d b c : Nat) (h : account «rav-pappa» d b c ∨ account «rav-huna-b-r-yehoshua» d b c) (k : 0<d) : (b<c ↔ account «rav-huna-b-r-yehoshua» d b c) := by
  have distinct : «rav-pappa» ≠ «rav-huna-b-r-yehoshua» := by decide
  unfold account at *
  grind

end Talmud.HalfAssessmentOrigins
