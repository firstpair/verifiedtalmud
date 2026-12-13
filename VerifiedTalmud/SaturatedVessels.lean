import VerifiedTalmud.Catalog

namespace Talmud.SaturatedVessels
open Catalog
set_option autoImplicit false

def explains (p : Person) (l s : Prop) := (p=«rav-nachman-b-yaakov» ∧ l) ∨ (p=«abaye» ∧ (l ∨ s))

theorem extension (l s : Prop) : (explains «abaye» l s ∧ ¬explains «rav-nachman-b-yaakov» l s) ↔ ¬l ∧ s := by
  have distinct : «rav-nachman-b-yaakov» ≠ «abaye» := by decide
  unfold explains at *
  grind

theorem failure (l s : Prop) (h : ¬explains «abaye» l s) : ¬explains «rav-nachman-b-yaakov» l s ∧ ¬s := by
  have distinct : «rav-nachman-b-yaakov» ≠ «abaye» := by decide
  unfold explains at *
  grind

end Talmud.SaturatedVessels
