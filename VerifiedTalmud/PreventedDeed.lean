import VerifiedTalmud.Catalog

namespace Talmud.PreventedDeed
open Catalog
set_option autoImplicit false

def thought (p : Person) (f i c : Prop) := p=«rav-aha-b-yaakov» ∧ (c ↔ f ∨ i)

theorem ordinary (f i c : Prop) (h : thought «rav-aha-b-yaakov» f i c) (x : ¬f) : (c ↔ i) ∧ (¬i → ¬c) := by
  unfold thought at *
  grind

theorem changed (f c : Prop) : (thought «rav-aha-b-yaakov» f True c ∧ ¬thought «rav-aha-b-yaakov» f False c) ↔ c ∧ ¬f := by
  unfold thought at *
  grind

end Talmud.PreventedDeed
