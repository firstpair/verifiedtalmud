import VerifiedTalmud.Catalog

namespace Talmud.PriestlySignal
open Catalog
set_option autoImplicit false

def needed (p : Person) (o v : Prop) := p=«rabbi-yishmael-b-elisha» ∧ (o ∧ ¬v)

theorem challenge (o v : Prop) : (o ∧ ¬ needed «rabbi-yishmael-b-elisha» o v) ↔ o ∧ v := by
  unfold needed at *
  grind

theorem identification (v : Prop) : (needed «rabbi-yishmael-b-elisha» True v ↔ needed «rabbi-yishmael-b-elisha» False v) ↔ v := by
  unfold needed at *
  grind

end Talmud.PriestlySignal
