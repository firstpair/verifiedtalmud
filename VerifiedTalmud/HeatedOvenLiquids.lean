import VerifiedTalmud.Catalog

namespace Talmud.HeatedOvenLiquids
open Catalog
set_option autoImplicit false

def impure (p : Person) (s h : Prop) := h ∨ (p=«rabbi-shimon-b-lakish» ∧ s)

theorem dispute (s h : Prop) : (impure «rabbi-shimon-b-lakish» s h ∧ ¬impure «rabbi-yochanan-b-napacha» s h ↔ s ∧ ¬h) := by
  have distinct : «rabbi-shimon-b-lakish» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold impure at *
  grind

theorem transition (s : Prop) : ((impure «rabbi-shimon-b-lakish» s True ∧ ¬impure «rabbi-shimon-b-lakish» s False) ↔ ¬s) ∧ (impure «rabbi-yochanan-b-napacha» s True ∧ ¬impure «rabbi-yochanan-b-napacha» s False) := by
  have distinct : «rabbi-shimon-b-lakish» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold impure at *
  grind

end Talmud.HeatedOvenLiquids
