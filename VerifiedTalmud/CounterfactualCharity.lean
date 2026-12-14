import VerifiedTalmud.Catalog

namespace Talmud.CounterfactualCharity
open Catalog
set_option autoImplicit false

def saying (p : Person) (f d : Prop) := p=«rabbi-elazar-b-pedat» ∧ (¬f → d)

theorem necessary (f d : Prop) (x : saying «rabbi-elazar-b-pedat» f d) (h : ¬d) : f ∧ ¬(saying «rabbi-elazar-b-pedat» False d) := by
  unfold saying at *
  grind

theorem not_sufficient (f : Prop) : (saying «rabbi-elazar-b-pedat» f False ∧ saying «rabbi-elazar-b-pedat» f True) ↔ f := by
  unfold saying at *
  grind

end Talmud.CounterfactualCharity
