import VerifiedTalmud.Catalog

namespace Talmud.LivingAwe
open Catalog
set_option autoImplicit false

def guard (p : Person) (l g : Prop) := p=«rabbi-shimon-b-elazar» ∧ (g ↔ ¬l)

theorem contrast (l g m : Prop) (h : guard «rabbi-shimon-b-elazar» l g) (k : guard «rabbi-shimon-b-elazar» (¬l) m) : (g ∨ m) ∧ ¬(g ∧ m) := by
  unfold guard at *
  grind

theorem criterion (l m g : Prop) (h : guard «rabbi-shimon-b-elazar» l g) (k : guard «rabbi-shimon-b-elazar» m g) : l ↔ m := by
  unfold guard at *
  grind

end Talmud.LivingAwe
