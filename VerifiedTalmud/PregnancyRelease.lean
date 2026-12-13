import VerifiedTalmud.Catalog

namespace Talmud.PregnancyRelease
open Catalog
set_option autoImplicit false

def effective (p : Person) (c : Prop) := p=«rabbi-yochanan-b-napacha» ∧ c ∨ p=«rabbi-shimon-b-lakish» ∧ False

theorem difference (c : Prop) : effective «rabbi-yochanan-b-napacha» c ∧ ¬effective «rabbi-shimon-b-lakish» c ↔ c := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold effective at *
  grind

theorem identify (p : Person) (c : Prop) (a : effective p c) : p=«rabbi-yochanan-b-napacha» ∧ c ∧ ¬effective «rabbi-shimon-b-lakish» c := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold effective at *
  grind

end Talmud.PregnancyRelease
