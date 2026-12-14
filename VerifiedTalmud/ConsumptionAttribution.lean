import VerifiedTalmud.Catalog

namespace Talmud.ConsumptionAttribution
open Catalog
set_option autoImplicit false

def reading (p : Person) (j m a : Prop) := p=«rav» ∧ (¬a ∧ (j → m))

theorem contrast (j m a : Prop) (h : reading «rav» j m a) (k : j) : m ∧ (m≠a) := by
  unfold reading at *
  grind

theorem limit (j m : Prop) : (reading «rav» j m False ∧ ¬m ↔ ¬j ∧ ¬m) := by
  unfold reading at *
  grind

end Talmud.ConsumptionAttribution
