import VerifiedTalmud.Catalog

namespace Talmud.SongAlternation
open Catalog
set_option autoImplicit false

def rows (p : Person) (e a b : Prop) := p=«rabbi-hanina-b-pappa» ∧ ((b ↔ (a ↔ e)))

theorem cycle (e a b c : Prop) (x : rows «rabbi-hanina-b-pappa» e a b) (y : rows «rabbi-hanina-b-pappa» e b c) : a ↔ c := by
  unfold rows at *
  grind

theorem detect (e a b : Prop) (x : rows «rabbi-hanina-b-pappa» e a b) : (a ↔ b) ↔ e := by
  unfold rows at *
  grind

end Talmud.SongAlternation
