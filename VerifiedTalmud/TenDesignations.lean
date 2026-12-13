import VerifiedTalmud.Catalog

namespace Talmud.TenDesignations
open Catalog
set_option autoImplicit false

def retained (p : Person) (u i : Prop) (n t : Nat) := p=«rabbah-b-avuha» ∧ ((u ∨ i) ∧ n=10 ∧ t=1)

theorem cases (u i : Prop) (n t : Nat) (h : retained «rabbah-b-avuha» u i n t) : n-t=9 ∧ (retained «rabbah-b-avuha» False i n t ↔ i) ∧ (retained «rabbah-b-avuha» u False n t ↔ u) := by
  unfold retained at *
  grind

theorem underdetermined (n t : Nat) (x : retained «rabbah-b-avuha» True False n t) : retained «rabbah-b-avuha» False True n t ∧ ¬retained «rabbah-b-avuha» False False n t := by
  unfold retained at *
  grind

end Talmud.TenDesignations
