import VerifiedTalmud.Catalog

namespace Talmud.IronPartition
open Catalog
set_option autoImplicit false

def joinPrayer (p : Person) (b : Prop) := p=«rav» ∧ ¬b ∨ p=«rabbi-yehoshua-b-levi»

theorem difference (b : Prop) : joinPrayer «rabbi-yehoshua-b-levi» b ∧ ¬joinPrayer «rav» b ↔ b := by
  have distinct : «rav» ≠ «rabbi-yehoshua-b-levi» := by decide
  unfold joinPrayer at *
  grind

theorem invariance (p : Person) (x : joinPrayer p False) : (joinPrayer p True ↔ joinPrayer p False) ↔ p=«rabbi-yehoshua-b-levi» := by
  have distinct : «rav» ≠ «rabbi-yehoshua-b-levi» := by decide
  unfold joinPrayer at *
  grind

end Talmud.IronPartition
