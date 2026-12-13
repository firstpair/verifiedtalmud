import VerifiedTalmud.Catalog

namespace Talmud.NamedGroup
open Catalog
set_option autoImplicit false

def reading (p : Person) (full : Prop) (n t : Nat) := p=«rav-pappa» ∧ (full ↔ n=t)

theorem swap (n t : Nat) (h : n<t) : reading «rav-pappa» False n t ∧ ¬reading «rav-pappa» True n t ∧ reading «rav-pappa» True t t := by
  unfold reading at *
  grind

theorem unknown (x y : Prop) (n t : Nat) (a : reading «rav-pappa» x n t) (b : reading «rav-pappa» (¬y) n t) : (x ↔ ¬y) ∧ ¬(x ↔ y) := by
  unfold reading at *
  grind

end Talmud.NamedGroup
