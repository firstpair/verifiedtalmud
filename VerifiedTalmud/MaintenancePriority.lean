import VerifiedTalmud.Catalog

namespace Talmud.MaintenancePriority
open Catalog
set_option autoImplicit false

def maintenance (p : Person) (m k l : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (m ∧ ¬k ∧ ¬l)

theorem objection (m k l : Prop) : (m ∧ ¬maintenance «rabbi-yochanan-b-napacha» m k l) ↔ m ∧ (k ∨ l) := by
  unfold maintenance at *
  grind

theorem remove (m k l : Prop) (x : m) : (maintenance «rabbi-yochanan-b-napacha» m False l ∨ maintenance «rabbi-yochanan-b-napacha» m k False) ↔ ¬(k ∧ l) := by
  unfold maintenance at *
  grind

end Talmud.MaintenancePriority
