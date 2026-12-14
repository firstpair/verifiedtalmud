import VerifiedTalmud.Catalog

namespace Talmud.CheckedNestPossibility
open Catalog
set_option autoImplicit false

def prior (p : Person) (c r : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (¬c ∨ r)

theorem afterCheck (c r : Prop) (h : c) : (prior «rabbi-yochanan-b-napacha» c r ↔ r) ∧ ¬prior «rabbi-yochanan-b-napacha» c False := by
  unfold prior at *
  grind

theorem difference (c r : Prop) : (prior «rabbi-yochanan-b-napacha» False r ∧ ¬prior «rabbi-yochanan-b-napacha» c r) ↔ c ∧ ¬r := by
  unfold prior at *
  grind

end Talmud.CheckedNestPossibility
