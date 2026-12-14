import VerifiedTalmud.Catalog

namespace Talmud.TimingOfFinding
open Catalog
set_option autoImplicit false

def reading (p : Person) (a b c : Prop) := p=«rava» ∧ ((b → a) ∧ (c → ¬a))

theorem separate (a b c : Prop) (x : reading «rava» a b c) (h : b) : ¬c ∧ ¬(reading «rava» a b True) := by
  unfold reading at *
  grind

theorem scope (b c : Prop) : (reading «rava» True b c ∨ reading «rava» False b c) ↔ ¬(b ∧ c) := by
  unfold reading at *
  grind

end Talmud.TimingOfFinding
