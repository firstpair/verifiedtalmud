import VerifiedTalmud.Catalog

namespace Talmud.ValuableWood
open Catalog
set_option autoImplicit false

def nullified (p : Person) (v _f _r : Prop) := p=«rabbi-yochanan-b-napacha» ∨ p=«rabbi-shimon-b-lakish» ∧ ¬v

theorem split (v f r : Prop) : (nullified «rabbi-yochanan-b-napacha» v f r ∧ ¬nullified «rabbi-shimon-b-lakish» v f r) ↔ v := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold nullified at *
  grind

theorem noEscape (v f r : Prop) (x : ¬nullified «rabbi-shimon-b-lakish» v f r) : nullified «rabbi-yochanan-b-napacha» v (¬f) (¬r) ∧ ¬nullified «rabbi-shimon-b-lakish» v (¬f) (¬r) := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold nullified at *
  grind

end Talmud.ValuableWood
