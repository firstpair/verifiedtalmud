import VerifiedTalmud.Catalog

namespace Talmud.ProjectionObjection
open Catalog
set_option autoImplicit false

def protest (p : Person) (courtOwner fearsLook : Prop) :=
  p = «rav-huna» ∧ courtOwner ∧ fearsLook

theorem gap (court risk : Prop) :
    (protest «rav-huna» court risk ∧ ¬protest «rav-yehudah-b-yechezkel» court risk) ↔
    court ∧ risk := by
  have d : «rav-huna» ≠ «rav-yehudah-b-yechezkel» := by decide
  unfold protest
  grind

theorem bothDirections (r : Prop) :
    (∀ c : Prop, ¬protest «rav-huna» c r) ↔ ¬r := by
  constructor
  · intro h
    simpa [protest] using h True
  · intro h c
    simp [protest,h]

end Talmud.ProjectionObjection
