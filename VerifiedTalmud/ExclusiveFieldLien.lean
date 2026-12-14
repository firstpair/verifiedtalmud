import VerifiedTalmud.Catalog

namespace Talmud.ExclusiveFieldLien
open Catalog
set_option autoImplicit false

def route (p : Person) (e f a b : Prop) := p=«rabbi-elazar-b-pedat» ∧ (a ∧ (b ↔ f ∧ ¬e))

theorem choice (e f a b : Prop) (h : route «rabbi-elazar-b-pedat» e f a b) : ((a ∧ b) ↔ f ∧ ¬e) := by
  unfold route at *
  grind

theorem diagnose (e f a b : Prop) (h : route «rabbi-elazar-b-pedat» e f a b) (k : f) : (a ∧ ¬b ↔ e) := by
  unfold route at *
  grind

end Talmud.ExclusiveFieldLien
