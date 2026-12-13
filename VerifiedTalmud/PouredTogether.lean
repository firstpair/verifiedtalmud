import VerifiedTalmud.Catalog

namespace Talmud.PouredTogether
open Catalog
set_option autoImplicit false

def transfer (b g m : Prop) := (b ∧ (m → (b ↔ g)))

theorem omission (b g m : Prop) (h : transfer b g m) (s : ¬g) : ¬m := by
  unfold transfer at *
  grind

theorem limit (m : Prop) : (∀ b g : Prop, transfer b g m → g) ↔ m := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro n
    exact h True False ⟨trivial, fun u => (n u).elim⟩
  · exact fun h _ _ k => (k.2 h).mp k.1

end Talmud.PouredTogether
