import VerifiedTalmud.Catalog

namespace Talmud.TreasurySuspicion
open Catalog
set_option autoImplicit false

def suspect (p : Person) (h s : Prop) := p=«rabbi-eliezer-b-hyrcanus» ∧ (s ↔ h) ∨ p=«rabbi-yehoshua-b-hananyah» ∧ ¬s

theorem overlap (h s : Prop) : suspect «rabbi-eliezer-b-hyrcanus» h s ∧ suspect «rabbi-yehoshua-b-hananyah» h s ↔ ¬h ∧ ¬s := by
  have distinct : «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-yehoshua-b-hananyah» := by decide
  unfold suspect at *
  grind

theorem independence (h : Prop) (a : suspect «rabbi-eliezer-b-hyrcanus» h False) : ¬h ∧ suspect «rabbi-yehoshua-b-hananyah» h False := by
  have distinct : «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-yehoshua-b-hananyah» := by decide
  unfold suspect at *
  grind

end Talmud.TreasurySuspicion
