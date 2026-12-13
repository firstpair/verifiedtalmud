import VerifiedTalmud.Catalog

namespace Talmud.LiftedIdentity
open Catalog
set_option autoImplicit false

def identity (p : Person) (i d : Prop) := p=«rav-zera» ∧ ((i → ¬d))

theorem objection (i d : Prop) (x : identity «rav-zera» i d) (y : d) : ¬i ∧ ¬identity «rav-zera» True d := by
  unfold identity at *
  grind

theorem scope (d : Prop) : (identity «rav-zera» True d ∧ identity «rav-zera» False d) ↔ ¬d := by
  unfold identity at *
  grind

end Talmud.LiftedIdentity
