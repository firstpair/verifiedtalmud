import VerifiedTalmud.Catalog

namespace Talmud.TrusteeException
open Catalog
set_option autoImplicit false

def cases (p : Person) (a b : Prop) := p=«rabbi-yirmeyah» ∧ (¬a ∧ b)

theorem failure (a b : Prop) (x : cases «rabbi-yirmeyah» a b) (u : Prop) : ¬((u ↔ a) ∧ (u ↔ b)) := by
  unfold cases at *
  grind

theorem distinguish (a b : Prop) (x : cases «rabbi-yirmeyah» a b) (c d : Prop) (h : (c ↔ d) → (a ↔ b)) : ¬(c ↔ d) ∧ (c ↔ ¬d) := by
  unfold cases at *
  grind

end Talmud.TrusteeException
