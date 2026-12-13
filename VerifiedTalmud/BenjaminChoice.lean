import VerifiedTalmud.Catalog

namespace Talmud.BenjaminChoice
open Catalog
set_option autoImplicit false

def choice (p : Person) (c b h e : Prop) := p=«rabbi-chiyya» ∧ ((h → b) ∧ (c → ¬(e ∧ b)))

theorem reading (c b h e : Prop) (x : choice «rabbi-chiyya» c b h e) (y : c ∧ h) : b ∧ ¬e := by
  unfold choice at *
  grind

theorem objection (c h e : Prop) : (choice «rabbi-chiyya» c True h e ∨ choice «rabbi-chiyya» c False h e) ↔ ¬(c ∧ h ∧ e) := by
  unfold choice at *
  grind

end Talmud.BenjaminChoice
