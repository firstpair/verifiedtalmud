import VerifiedTalmud.Catalog

namespace Talmud.BenefitForMinor
open Catalog
set_option autoImplicit false

def acquire (p : Person) (m a : Prop) := p=«rabbi-eliezer-b-hyrcanus» ∧ ¬m ∧ a ∨ p=«rabbi-yehoshua-b-hananyah» ∧ a

theorem difference (m a : Prop) : (acquire «rabbi-yehoshua-b-hananyah» m a ∧ ¬ acquire «rabbi-eliezer-b-hyrcanus» m a) ↔ m ∧ a := by
  have distinct : «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-yehoshua-b-hananyah» := by decide
  unfold acquire at *
  grind

theorem adults (m a : Prop) (x : acquire «rabbi-eliezer-b-hyrcanus» m a) : acquire «rabbi-yehoshua-b-hananyah» m a ∧ acquire «rabbi-yehoshua-b-hananyah» True a ∧ ¬ acquire «rabbi-eliezer-b-hyrcanus» True a := by
  have distinct : «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-yehoshua-b-hananyah» := by decide
  unfold acquire at *
  grind

end Talmud.BenefitForMinor
