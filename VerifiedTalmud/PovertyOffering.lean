import VerifiedTalmud.Catalog

namespace Talmud.PovertyOffering
open Catalog
set_option autoImplicit false

def poor (p : Person) (g s : Prop) := p=«rabbi-yehudah-b-ilai» ∧ g ∨ p=«shimon-bar-yochai» ∧ s

theorem change (g s : Prop) : poor «shimon-bar-yochai» g s ∧ ¬poor «rabbi-yehudah-b-ilai» g s ↔ s ∧ ¬g := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «shimon-bar-yochai» := by decide
  unfold poor at *
  grind

theorem agree (g s : Prop) : (poor «rabbi-yehudah-b-ilai» g s ↔ poor «shimon-bar-yochai» g s) ↔ (g ↔ s) := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «shimon-bar-yochai» := by decide
  unfold poor at *
  grind

end Talmud.PovertyOffering
