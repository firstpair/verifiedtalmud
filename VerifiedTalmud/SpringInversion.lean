import VerifiedTalmud.Catalog

namespace Talmud.SpringInversion
open Catalog
set_option autoImplicit false

def season (p : Person) (s h w : Prop) := p=«rabbi-natan-habavli» ∧ ((h ↔ s) ∧ (w ↔ ¬s))

theorem inverse (s h w : Prop) (x : season «rabbi-natan-habavli» s h w) : (h ↔ ¬w) ∧ (w ↔ ¬h) := by
  unfold season at *
  grind

theorem comparison (a b h d w y : Prop) (x : season «rabbi-natan-habavli» a h w) (z : season «rabbi-natan-habavli» b d y) : ((h ↔ d) ↔ (w ↔ y)) ∧ ((a ↔ b) ↔ (h ↔ d)) := by
  unfold season at *
  grind

end Talmud.SpringInversion
