import VerifiedTalmud.Catalog

namespace Talmud.SubmergedLineage
open Catalog
set_option autoImplicit false

def inquiry (p : Person) (s i u v : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((s → ¬i) ∧ (s → ¬u) ∧ (u → v))

theorem publicCase (s i u v : Prop) (x : inquiry «rabbi-yochanan-b-napacha» s i u v) (q : i ∨ u) : ¬s ∧ (¬i → v) := by
  unfold inquiry at *
  grind

theorem privateRecord (s i u : Prop) : (inquiry «rabbi-yochanan-b-napacha» s i u False ∧ inquiry «rabbi-yochanan-b-napacha» s i u True) ↔ ¬u ∧ ¬(s ∧ i) := by
  unfold inquiry at *
  grind

end Talmud.SubmergedLineage
