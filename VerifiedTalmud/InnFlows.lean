import VerifiedTalmud.Catalog

namespace Talmud.InnFlows
open Catalog
set_option autoImplicit false

/- Distinct handovers, not a claim that the produce was actually switched.
   The quantities count lots that are to be examined for tithing. -/
def events (p : Person) (outgoing incoming : Nat) :=
  if p = «rabbi-yose-b-chalafta» then incoming else outgoing + incoming

theorem reconstruct (a b m y : Nat) :
    a+b=m ∧ events «rabbi-yose-b-chalafta» a b=y ↔ y≤m ∧ a=m-y ∧ b=y := by
  simp [events]
  omega

theorem bound (a b : Nat) :
    a+b ≤ 2 * events «rabbi-yose-b-chalafta» a b ↔ a≤b := by
  simp [events]
  omega

end Talmud.InnFlows
