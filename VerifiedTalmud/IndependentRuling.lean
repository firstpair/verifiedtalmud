import VerifiedTalmud.Catalog

namespace Talmud.IndependentRuling
open Catalog
set_option autoImplicit false

def counted (authority speaker : Person) (adopted shared transmitted : Prop) :=
  authority = «rabbi-elazar-b-pedat» ∧ speaker = «rabbi-eliezer-b-hyrcanus» ∧
    adopted ∧ ¬shared ∧ ¬transmitted

theorem exclusions (agrees reported : Prop) :
    (¬counted «rabbi-elazar-b-pedat» «rabbi-eliezer-b-hyrcanus» True agrees False ∧
      ¬counted «rabbi-elazar-b-pedat» «rabbi-eliezer-b-hyrcanus» True False reported) ↔
      agrees ∧ reported := by
  have distinct : «rabbi-elazar-b-pedat» ≠ «rabbi-eliezer-b-hyrcanus» := by decide
  unfold counted at *
  grind

theorem residual (a s t : Prop) (h : a) (x : ¬counted «rabbi-elazar-b-pedat» «rabbi-eliezer-b-hyrcanus» a s t)
    (unique : ¬(s ∧ t)) : (s ↔ ¬t) ∧ (t ↔ ¬s) := by
  have distinct : «rabbi-elazar-b-pedat» ≠ «rabbi-eliezer-b-hyrcanus» := by decide
  unfold counted at *
  grind

end Talmud.IndependentRuling
