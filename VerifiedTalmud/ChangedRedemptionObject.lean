import VerifiedTalmud.Catalog

namespace Talmud.ChangedRedemptionObject
open Catalog
set_option autoImplicit false

def objection (p : Person) (w c : Prop) := w ∧ (p=«rabbi-yochanan-b-napacha» ∨ (p=«rabbi-shimon-b-lakish» ∧ ¬c))

theorem narrow (w c : Prop) (k : objection «rabbi-shimon-b-lakish» w c) : objection «rabbi-yochanan-b-napacha» w c ∧ ¬c := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold objection at *
  grind

theorem difference (w c : Prop) : (objection «rabbi-yochanan-b-napacha» w c ∧ ¬objection «rabbi-shimon-b-lakish» w c) ↔ w ∧ c := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold objection at *
  grind

end Talmud.ChangedRedemptionObject
