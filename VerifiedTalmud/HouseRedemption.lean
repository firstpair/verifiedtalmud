import VerifiedTalmud.Catalog

namespace Talmud.HouseRedemption
open Catalog
set_option autoImplicit false

def compliant (p : Person) (r : Prop) := p=«rabbi-yehoshua-b-hananyah» ∨ r

theorem distinction (r : Prop) : (compliant «rabbi-yehoshua-b-hananyah» r ∧ ¬compliant «rabbi-eliezer-b-hyrcanus» r) ↔ ¬r := by
  have distinct : «rabbi-yehoshua-b-hananyah» ≠ «rabbi-eliezer-b-hyrcanus» := by decide
  unfold compliant at *
  grind

theorem limits (r : Prop) (h : compliant «rabbi-eliezer-b-hyrcanus» r) : compliant «rabbi-yehoshua-b-hananyah» r ∧ ¬compliant «rabbi-eliezer-b-hyrcanus» (¬r) := by
  have distinct : «rabbi-yehoshua-b-hananyah» ≠ «rabbi-eliezer-b-hyrcanus» := by decide
  unfold compliant at *
  grind

end Talmud.HouseRedemption
