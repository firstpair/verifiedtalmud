import VerifiedTalmud.Catalog

namespace Talmud.ContextualPraise
open Catalog
set_option autoImplicit false

def praise (p : Person) (c g : Prop) := p=«rabbi-elazar-b-pedat» ∧ (c → g)

theorem objection (c g : Prop) (h : praise «rabbi-elazar-b-pedat» c g) (x : ¬g) : ¬c ∧ praise «rabbi-elazar-b-pedat» c True := by
  unfold praise at *
  grind

theorem scope (c g : Prop) (h : praise «rabbi-elazar-b-pedat» c g) (x : c) (u : Prop) : (g ∧ ¬u) ↔ ¬u := by
  unfold praise at *
  grind

end Talmud.ContextualPraise
