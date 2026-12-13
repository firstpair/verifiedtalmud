import VerifiedTalmud.Catalog

namespace Talmud.DifferentVictim
open Catalog
set_option autoImplicit false

def reading (p : Person) (m l e : Prop) := p=«shimon-bar-yochai» ∧ ((m ∨ l) ∧ ¬(m ∧ l) ∧ (l → e) ∧ ¬e)

theorem money (m l e : Prop) (x : reading «shimon-bar-yochai» m l e) : m ∧ ¬l := by
  unfold reading at *
  grind

theorem failure (m l e : Prop) (x : ¬m) (y : m ∨ l) (z : l → e) : e ∧ ¬reading «shimon-bar-yochai» m l e := by
  unfold reading at *
  grind

end Talmud.DifferentVictim
