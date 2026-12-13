import VerifiedTalmud.Catalog

namespace Talmud.PriorWater
open Catalog
set_option autoImplicit false

def water (p : Person) (a h : Prop) := p=«rav-yehudah-b-yechezkel» ∧ (a ↔ h)

theorem across (a h b k : Prop) (x : water «rav-yehudah-b-yechezkel» a h) (y : water «rav-yehudah-b-yechezkel» b k) : (a ↔ b) ↔ (h ↔ k) := by
  unfold water at *
  grind

theorem blind (h : Prop) : ¬∃ a, water «rav-yehudah-b-yechezkel» a h ∧ water «rav-yehudah-b-yechezkel» a (¬h) := by
  unfold water at *
  grind

end Talmud.PriorWater
