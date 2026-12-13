import VerifiedTalmud.Catalog

namespace Talmud.OnionRevision
open Catalog
set_option autoImplicit false

def answer (p : Person) (i e a : Prop) := p=«rava» ∧ (e ∧ ((i ∧ e) → a))

theorem force (i e a : Prop) (x : answer «rava» i e a) (h : i) : a ∧ ¬answer «rava» i e (¬a) := by
  unfold answer at *
  grind

theorem alternative : answer «rava» False True False ∧ answer «rava» False True True := by
  unfold answer at *
  grind

end Talmud.OnionRevision
