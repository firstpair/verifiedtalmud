import VerifiedTalmud.Catalog

namespace Talmud.GiddelTiming
open Catalog
set_option autoImplicit false

def restriction (p : Person) (r k b : Prop) := p=«rav-giddel» ∧ ((k → r) ∧ (k ↔ b))

theorem before (r k b : Prop) (x : restriction «rav-giddel» r k b) (a : ¬r) : ¬k ∧ ¬b := by
  unfold restriction at *
  grind

theorem insufficient (r : Prop) : (restriction «rav-giddel» r True True ↔ r) ∧ restriction «rav-giddel» r False False := by
  unfold restriction at *
  grind

end Talmud.GiddelTiming
