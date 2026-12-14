import VerifiedTalmud.Catalog

namespace Talmud.LoafWordingThreshold
open Catalog
set_option autoImplicit false

def counted (p : Person) (w : Prop) (q l a : Nat) := p=«rava» ∧ ((w ∧ l≤a) ∨ (¬w ∧ q≤a))

theorem interval (q l a : Nat) : (counted «rava» False q l a ∧ ¬counted «rava» True q l a) ↔ q≤a ∧ a<l ∧ q<l := by
  unfold counted at *
  grind

theorem newScope (q l : Nat) (x : q≤l) : (counted «rava» True q l q ↔ counted «rava» False q l q) ↔ q=l := by
  unfold counted at *
  grind

end Talmud.LoafWordingThreshold
