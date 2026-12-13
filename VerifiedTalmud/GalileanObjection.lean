import VerifiedTalmud.Catalog

namespace Talmud.GalileanObjection
open Catalog
set_option autoImplicit false

def uniform (p : Person) (m a b : Prop) := p=«rabbi-yose-hagelili» ∧ (m → (a ↔ b))

theorem refute (m a b : Prop) (x : a) (y : ¬b) : ¬uniform «rabbi-yose-hagelili» m a b ↔ m := by
  unfold uniform at *
  grind

theorem chain (m a b c : Prop) (x : uniform «rabbi-yose-hagelili» m a b) (y : uniform «rabbi-yose-hagelili» m b c) (z : a) (w : ¬c) : ¬m := by
  unfold uniform at *
  grind

end Talmud.GalileanObjection
