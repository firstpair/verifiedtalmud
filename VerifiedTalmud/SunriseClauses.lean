import VerifiedTalmud.Catalog

namespace Talmud.SunriseClauses
open Catalog
set_option autoImplicit false

def date (p : Person) (c s : Prop) := p=«rabi» ∧ s ∨ p=«rav-huna» ∧ c ∧ s

theorem wording (c s : Prop) : date «rabi» c s ∧ ¬date «rav-huna» c s ↔ s ∧ ¬c := by
  have distinct : «rabi» ≠ «rav-huna» := by decide
  unfold date at *
  grind

theorem common (c s : Prop) (h : date «rav-huna» c s) : date «rabi» c s ∧ s ∧ c := by
  have distinct : «rabi» ≠ «rav-huna» := by decide
  unfold date at *
  grind

end Talmud.SunriseClauses
