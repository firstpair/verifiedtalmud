import VerifiedTalmud.Catalog

namespace Talmud.GrapeInterior
open Catalog
set_option autoImplicit false

def broad (p : Person) (l s m : Prop) := p=«rabbi-yishmael-b-elisha» ∧ (l ∧ s ∧ m)

theorem extension (l s m : Prop) (x : broad «rabbi-yishmael-b-elisha» l s m) : m ∧ ¬broad «rabbi-yishmael-b-elisha» False s m ∧ ¬broad «rabbi-yishmael-b-elisha» l False m := by
  unfold broad at *
  grind

theorem specific (l s : Prop) : (broad «rabbi-yishmael-b-elisha» l s True ∧ ¬broad «rabbi-yishmael-b-elisha» l s False) ↔ l ∧ s := by
  unfold broad at *
  grind

end Talmud.GrapeInterior
