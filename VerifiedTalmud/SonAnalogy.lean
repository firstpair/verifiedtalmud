import VerifiedTalmud.Catalog

namespace Talmud.SonAnalogy
open Catalog
set_option autoImplicit false

def challenge (p : Person) (i b g : Prop) := p=«rav-zera» ∧ (i ∧ b ∧ ¬g)

theorem analogy (i b g : Prop) (h : challenge «rav-zera» i b g) : ¬(i → g) ∧ ¬(b → g) := by
  unfold challenge at *
  grind

theorem transfer (i b g q : Prop) (x : challenge «rav-zera» i b g) : ¬((i ∨ b → q) ∧ (q → g)) ∧ ((b ∧ q → g) ↔ ¬q) := by
  unfold challenge at *
  grind

end Talmud.SonAnalogy
