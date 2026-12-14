import VerifiedTalmud.Catalog

namespace Talmud.OuterResidentObjection
open Catalog
set_option autoImplicit false

def test (p : Person) (i o : Prop) := p=«rav-yosef-b-chiyya» ∧ ((i → o) ∧ i)

theorem redundant (i o : Prop) (x : test «rav-yosef-b-chiyya» i o) : o ∧ ¬(o ∧ ¬i) := by
  unfold test at *
  grind

theorem insufficient : ¬(∀ i o : Prop, (i → o) → o → test «rav-yosef-b-chiyya» i o) := by
 intro h
 have t := h False True (by simp) trivial
 simp [test] at t

end Talmud.OuterResidentObjection
