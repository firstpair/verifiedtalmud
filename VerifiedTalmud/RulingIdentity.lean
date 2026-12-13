import VerifiedTalmud.Catalog

namespace Talmud.RulingIdentity
open Catalog
set_option autoImplicit false

def known (p : Person) (k s o : Prop) := p=«rav-zera» ∧ (k ∧ (s → o))

theorem unclear (k : Prop) (x : k) : known «rav-zera» k False False ∧ ¬ known «rav-zera» k True False := by
  unfold known at *
  grind

theorem bar (k s o : Prop) (a : known «rav-zera» k s o) (h : ¬o) : ¬s ∧ ¬(k → s) ∧ known «rav-zera» k False True := by
  unfold known at *
  grind

end Talmud.RulingIdentity
