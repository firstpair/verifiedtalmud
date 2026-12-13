import VerifiedTalmud.Catalog

namespace Talmud.TacitRedemption
open Catalog
set_option autoImplicit false

def tacit (p : Person) (t b : Prop) := p=«rabbi-yose-b-chalafta» ∧ t ∧ b ∨ p=«rabbi-yehudah-b-ilai» ∧ ¬t ∧ ¬b

theorem coupled (t b : Prop) : (tacit «rabbi-yose-b-chalafta» t b ∨ tacit «rabbi-yehudah-b-ilai» t b) ↔ (t ↔ b) := by
  have distinct : «rabbi-yose-b-chalafta» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold tacit at *
  grind

theorem observation (t b : Prop) (h : tacit «rabbi-yose-b-chalafta» t b ∨ tacit «rabbi-yehudah-b-ilai» t b) : (tacit «rabbi-yose-b-chalafta» t b ↔ b) ∧ (tacit «rabbi-yehudah-b-ilai» t b ↔ ¬t) := by
  have distinct : «rabbi-yose-b-chalafta» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold tacit at *
  grind

end Talmud.TacitRedemption
