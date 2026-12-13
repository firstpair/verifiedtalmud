import VerifiedTalmud.Catalog

namespace Talmud.LampRationales
open Catalog
set_option autoImplicit false

def grounds (p : Person) (s r u : Prop) := p=«rabbi-yirmeyah» ∧ (¬r ∧ (s → ¬u))

theorem both (r u : Prop) : (grounds «rabbi-yirmeyah» False r u ∧ grounds «rabbi-yirmeyah» True r u) ↔ ¬r ∧ ¬u := by
  unfold grounds at *
  grind

theorem difference (r u : Prop) : (grounds «rabbi-yirmeyah» False r u ∧ ¬grounds «rabbi-yirmeyah» True r u) ↔ ¬r ∧ u := by
  unfold grounds at *
  grind

end Talmud.LampRationales
