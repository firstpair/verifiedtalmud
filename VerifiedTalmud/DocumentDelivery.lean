import VerifiedTalmud.Catalog

namespace Talmud.DocumentDelivery
open Catalog
set_option autoImplicit false

def transfer (p : Person) (w d t : Prop) := p=«rabbi-natan-habavli» ∧ ((t ↔ w ∧ d))

theorem completion (w d t : Prop) (x : transfer «rabbi-natan-habavli» w d t) : (w ∧ ¬t ↔ w ∧ ¬d) ∧ (d ∧ ¬t ↔ d ∧ ¬w) := by
  unfold transfer at *
  grind

theorem shortcut (w d : Prop) : (transfer «rabbi-natan-habavli» w d (w ∨ d) ↔ (w ↔ d)) := by
  unfold transfer at *
  grind

end Talmud.DocumentDelivery
