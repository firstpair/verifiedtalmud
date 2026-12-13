import VerifiedTalmud.Catalog

namespace Talmud.ScrollStudy
open Catalog
set_option autoImplicit false

def permitted (p : Person) (a s q : Prop) := p=«rabbi-yishmael-b-yose» ∧ (a ∨ s ∨ q)

theorem before (s q : Prop) : (¬permitted «rabbi-yishmael-b-yose» False s q ↔ ¬s ∧ ¬q) ∧ permitted «rabbi-yishmael-b-yose» True s q := by
  unfold permitted at *
  grind

theorem restrict (a s q : Prop) : (permitted «rabbi-yishmael-b-yose» a s q ∧ ¬a) ↔ ¬a ∧ (s ∨ q) := by
  unfold permitted at *
  grind

end Talmud.ScrollStudy
