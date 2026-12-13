import VerifiedTalmud.Catalog

namespace Talmud.DualGates
open Catalog
set_option autoImplicit false

/- Two possible gates. A cession or rental concerns the usual
   domain. The two operations are alternatives, not successive changes. -/
def selected (p : Person) (usual ceded rented : Bool) :=
  if p = «rav» ∧ (ceded || rented) = true then !usual else usual

theorem alternative (u c r : Bool) :
    selected «rav» u c r ≠ u ↔ c = true ∨ r = true := by
  cases u <;> cases c <;> cases r <;> decide

theorem cause (f : Bool → Bool) :
    ¬∀ u c r, c ≠ r → f (selected «rav» u c r) = c := by
  intro h
  have a := h true false true (by decide)
  have b := h true true false (by decide)
  simp [selected] at a b
  grind

end Talmud.DualGates
