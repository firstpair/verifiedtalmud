import VerifiedTalmud.Catalog

namespace Talmud.FifthWaiver
open Catalog
set_option autoImplicit false

/- Principal and fifth are separate obligations. No numerical
   interpretation of the fifth is required for the waiver rule. -/
def extra (p : Person) (ineligible : Bool) := p = «rabbi-meir» ∧ ineligible = true

def mayForgive (sacred : Prop) := ¬sacred

theorem chain (x : Bool) (sacred : Prop) (rule : sacred ↔ extra «rabbi-meir» x) :
    mayForgive sacred ↔ x = false := by
  simp [mayForgive,rule,extra]

theorem recover_pair (x y : Bool) (s t : Prop)
    (hs : s ↔ extra «rabbi-meir» x) (ht : t ↔ extra «rabbi-meir» y) :
    (mayForgive s ↔ mayForgive t) ↔ x=y := by
  rw [chain _ _ hs,chain _ _ ht]
  cases x <;> cases y <;> decide

end Talmud.FifthWaiver
