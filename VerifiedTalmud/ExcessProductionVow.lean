import VerifiedTalmud.Catalog

namespace Talmud.ExcessProductionVow
open Catalog
set_option autoImplicit false

def argument (p : Person) (w q : Nat) (s f : Prop) := p=«rabbi-akiva» ∧ ((q<w → s) ∧ (s → f))

theorem transfer (w q : Nat) (s f : Prop) (x : argument «rabbi-akiva» w q s f) (k : q<w) : f ∧ 0<w-q := by
  unfold argument at *
  grind

theorem reverse (w q : Nat) (s f : Prop) (x : argument «rabbi-akiva» w q s f) (k : ¬f) : w≤q ∧ ¬s := by
  unfold argument at *
  grind

end Talmud.ExcessProductionVow
