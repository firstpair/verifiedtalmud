import VerifiedTalmud.Catalog

namespace Talmud.CloudPath
open Catalog
set_option autoImplicit false

def path (p : Person) (s w c : Prop) := p=«rabbi-yishmael-b-elisha» ∧ ((w → s) ∧ (s → c))

theorem analog (s w c : Prop) (h : path «rabbi-yishmael-b-elisha» s w c) (x : w) : s ∧ c := by
  unfold path at *
  grind

theorem limit (s w c : Prop) (h : path «rabbi-yishmael-b-elisha» s w c) (x : ¬c) : ¬s ∧ ¬w := by
  unfold path at *
  grind

end Talmud.CloudPath
