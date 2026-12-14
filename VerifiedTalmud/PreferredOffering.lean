import VerifiedTalmud.Catalog

namespace Talmud.PreferredOffering
open Catalog
set_option autoImplicit false

def choices (p : Person) (s o b : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (¬(s ∧ o) ∧ ¬(b ∧ (s ∨ o)) ∧ (s ∨ o ∨ b))

theorem third (s o b : Prop) (x : choices «rabbi-yehudah-b-ilai» s o b) : (¬s ∧ ¬o ↔ b) := by
  unfold choices at *
  grind

theorem preference (s o b : Prop) (x : choices «rabbi-yehudah-b-ilai» s o b) (k : ¬b) : (s ↔ ¬o) ∧ ¬(choices «rabbi-yehudah-b-ilai» s s b) := by
  unfold choices at *
  grind

end Talmud.PreferredOffering
