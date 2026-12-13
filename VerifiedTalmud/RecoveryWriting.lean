import VerifiedTalmud.Catalog

namespace Talmud.RecoveryWriting
open Catalog
set_option autoImplicit false

def write (p : Person) (a r : Prop) := (p=«rabbi-yochanan-b-napacha» ∧ a) ∨ (p=«rabbi-shimon-b-lakish» ∧ a ∧ r)

theorem timing (a r : Prop) : (write «rabbi-yochanan-b-napacha» a r ∧ ¬write «rabbi-shimon-b-lakish» a r) ↔ a ∧ ¬r := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold write at *
  grind

theorem recover (a : Prop) : (write «rabbi-yochanan-b-napacha» a True ↔ write «rabbi-shimon-b-lakish» a True) ∧ (¬write «rabbi-shimon-b-lakish» a True ↔ ¬a) := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold write at *
  grind

end Talmud.RecoveryWriting
