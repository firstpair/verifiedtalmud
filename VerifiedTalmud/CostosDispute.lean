import VerifiedTalmud.Catalog

namespace Talmud.CostosDispute
open Catalog
set_option autoImplicit false

def severity (p : Person) (b i : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (¬b ∧ i)

theorem incompatible (b i : Prop) (h : severity «rabbi-yochanan-b-napacha» b i) : ¬(i → b) ∧ ¬(b ∧ ¬i) := by
  unfold severity at *
  grind

theorem minimum (b i : Prop) : severity «rabbi-yochanan-b-napacha» b i ↔ ¬(b ↔ i) ∧ (b → i) := by
  unfold severity at *
  grind

end Talmud.CostosDispute
