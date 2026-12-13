import VerifiedTalmud.Catalog

namespace Talmud.NaziritePrivileges
open Catalog
set_option autoImplicit false

def entitlement (p : Person) (m v s : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((v ↔ m) ∧ (s ↔ m))

theorem aligned (m v s : Prop) (x : entitlement «rabbi-yochanan-b-napacha» m v s) : (v ↔ s) ∧ ¬(v ∧ ¬s) := by
  unfold entitlement at *
  grind

theorem inverse (m v s : Prop) (x : entitlement «rabbi-yochanan-b-napacha» m v s) : entitlement «rabbi-yochanan-b-napacha» (¬m) (¬v) (¬s) ∧ ¬entitlement «rabbi-yochanan-b-napacha» (¬m) v s := by
  unfold entitlement at *
  grind

end Talmud.NaziritePrivileges
