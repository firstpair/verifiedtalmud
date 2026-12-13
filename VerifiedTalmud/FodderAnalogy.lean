import VerifiedTalmud.Catalog

namespace Talmud.FodderAnalogy
open Catalog
set_option autoImplicit false

def contrast (p : Person) (s o : Prop) := p=«rabbi-yonah» ∧ (s ∧ ¬o)

theorem transfer (s o : Prop) (x : contrast «rabbi-yonah» s o) : ¬(s → o) ∧ (o → s) := by
  unfold contrast at *
  grind

theorem extension (s o t : Prop) (x : contrast «rabbi-yonah» s o) : ¬((s ↔ t) ∧ (o ↔ t)) := by
  unfold contrast at *
  grind

end Talmud.FodderAnalogy
