import VerifiedTalmud.Catalog

namespace Talmud.SilentVows
open Catalog
set_option autoImplicit false

def contract (p : Person) (c k : Prop) := p=«rabbi-shimon-b-lakish» ∧ (k ↔ ¬c) ∨ p=«rabbi-yochanan-b-napacha» ∧ ¬k

theorem difference (c k : Prop) : (contract «rabbi-shimon-b-lakish» c k ∧ ¬contract «rabbi-yochanan-b-napacha» c k) ↔ ¬c ∧ k := by
  have distinct : «rabbi-shimon-b-lakish» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold contract at *
  grind

theorem agreement (c : Prop) : (∃ k : Prop, contract «rabbi-shimon-b-lakish» c k ∧ contract «rabbi-yochanan-b-napacha» c k) ↔ c := by
  have d : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold contract
  constructor
  · rintro ⟨k,h⟩
    grind
  · exact fun h => ⟨False,by grind⟩

end Talmud.SilentVows
