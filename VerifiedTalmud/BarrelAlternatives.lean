import VerifiedTalmud.Catalog

namespace Talmud.BarrelAlternatives
open Catalog
set_option autoImplicit false

def grounds (p : Person) (e m g : Prop) := p=«rabbi-elazar-b-pedat» ∧ ((e ∧ m) ∨ g)

theorem forceMajority (e m g : Prop) : (grounds «rabbi-elazar-b-pedat» e m g ∧ ¬(e ∧ m)) ↔ g ∧ (¬e ∨ ¬m) := by
  unfold grounds at *
  grind

theorem notIdentifiable : grounds «rabbi-elazar-b-pedat» True True False ∧ grounds «rabbi-elazar-b-pedat» False False True ∧ ¬ grounds «rabbi-elazar-b-pedat» True False False := by
  unfold grounds at *
  grind

end Talmud.BarrelAlternatives
