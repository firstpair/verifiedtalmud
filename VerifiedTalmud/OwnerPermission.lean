import VerifiedTalmud.Catalog

namespace Talmud.OwnerPermission
open Catalog
set_option autoImplicit false

def objections (speaker : Person) (b p : Prop) := speaker=«rabbi-yochanan-b-napacha» ∧ (b ∧ p)

theorem separate (b p : Prop) : (¬ objections «rabbi-yochanan-b-napacha» b p ∧ objections «rabbi-yochanan-b-napacha» b True) ↔ b ∧ ¬p := by
  unfold objections at *
  grind

theorem owner (b p : Prop) (x : objections «rabbi-yochanan-b-napacha» True p) (h : ¬ objections «rabbi-yochanan-b-napacha» b p) : p ∧ ¬b ∧ ¬ objections «rabbi-yochanan-b-napacha» b False := by
  unfold objections at *
  grind

end Talmud.OwnerPermission
