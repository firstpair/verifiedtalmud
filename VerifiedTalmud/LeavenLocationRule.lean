import VerifiedTalmud.Catalog

namespace Talmud.LeavenLocationRule
open Catalog
set_option autoImplicit false

def incurs (p : Person) (s g c i l : Prop) := (l ↔ (s ∨ g ∨ c) ∧ (p=«rabbi-yochanan-b-napacha» ∨ (p=«rabbi-shimon-b-lakish» ∧ i)))

theorem containment (s g c i l : Prop) (h : incurs «rabbi-shimon-b-lakish» s g c i l) (k : l) : incurs «rabbi-yochanan-b-napacha» s g c i l ∧ i := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold incurs at *
  grind

theorem division (s g c i : Prop) : (incurs «rabbi-yochanan-b-napacha» s g c i True ∧ incurs «rabbi-shimon-b-lakish» s g c i False) ↔ (s ∨ g ∨ c) ∧ ¬i := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold incurs at *
  grind

end Talmud.LeavenLocationRule
