import VerifiedTalmud.Catalog

namespace Talmud.JubileeGifts
open Catalog
set_option autoImplicit false

def returns (p : Person) (s g : Prop) := p=«rabbi-meir» ∧ s ∧ ¬g

theorem difference (s g : Prop) (h : ¬(s ∧ g)) : (s ∨ g) ∧ ¬returns «rabbi-meir» s g ↔ g ∧ ¬s := by
  unfold returns at *
  grind

theorem gift (s g : Prop) (h : g → ¬s) (a : g) : ¬returns «rabbi-meir» s g ∧ returns «rabbi-meir» True False := by
  unfold returns at *
  grind

end Talmud.JubileeGifts
