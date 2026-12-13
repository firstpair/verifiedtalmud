import VerifiedTalmud.Catalog

namespace Talmud.PurificationDate
open Catalog
set_option autoImplicit false

def status (p : Person) (s g d : Prop) := p=«shimon-bar-yochai» ∧ (d ↔ s) ∨ p=«rabbi-yehudah-b-ilai» ∧ (d ↔ g)

theorem agreement (s g d : Prop) (x : status «shimon-bar-yochai» s g d) : (status «rabbi-yehudah-b-ilai» s g d ↔ (s ↔ g)) := by
  have distinct : «shimon-bar-yochai» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold status at *
  grind

theorem opposite (s g : Prop) : (status «shimon-bar-yochai» s g True ∧ status «rabbi-yehudah-b-ilai» s g False) ↔ s ∧ ¬g := by
  have distinct : «shimon-bar-yochai» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold status at *
  grind

end Talmud.PurificationDate
