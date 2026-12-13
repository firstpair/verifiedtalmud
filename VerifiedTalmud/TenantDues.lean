import VerifiedTalmud.Catalog

namespace Talmud.TenantDues
open Catalog
set_option autoImplicit false

def dues (p : Person) (a b : Prop) := (p=«rabbi-meir» ∧ a ∧ ¬b) ∨ (p=«shimon-bar-yochai» ∧ ¬a ∧ b)

theorem opposed (a b : Prop) (x : dues «rabbi-meir» a b ∨ dues «shimon-bar-yochai» a b) : (a ↔ ¬b) ∧ (a ↔ dues «rabbi-meir» a b) := by
  have distinct : «rabbi-meir» ≠ «shimon-bar-yochai» := by decide
  unfold dues at *
  grind

theorem reverse (a b : Prop) (x : dues «rabbi-meir» a b) : dues «shimon-bar-yochai» b a ∧ ¬dues «shimon-bar-yochai» a b := by
  have distinct : «rabbi-meir» ≠ «shimon-bar-yochai» := by decide
  unfold dues at *
  grind

end Talmud.TenantDues
