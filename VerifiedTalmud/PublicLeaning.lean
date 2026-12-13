import VerifiedTalmud.Catalog

namespace Talmud.PublicLeaning
open Catalog
set_option autoImplicit false

def hands (p : Person) (b a s : Prop) := b ∨ p=«shimon-bar-yochai» ∧ a ∨ p=«rabbi-yehudah-b-ilai» ∧ s

theorem separate (b a s : Prop) : hands «shimon-bar-yochai» b a s ∧ ¬hands «rabbi-yehudah-b-ilai» b a s ↔ ¬b ∧ a ∧ ¬s := by
  have distinct : «shimon-bar-yochai» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold hands at *
  grind

theorem common (b a s : Prop) (h : ¬(a ∧ s)) : hands «rabbi-yehudah-b-ilai» b a s ∧ hands «shimon-bar-yochai» b a s ↔ b := by
  have distinct : «shimon-bar-yochai» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold hands at *
  grind

end Talmud.PublicLeaning
