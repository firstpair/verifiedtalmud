import VerifiedTalmud.Catalog

namespace Talmud.HouseholdLots
open Catalog
set_option autoImplicit false

def unequal (p : Person) (a b : Nat) (h : Prop) := p=«shmuel-(amora)» ∧ ¬h ∧ a≠b

theorem difference (a b : Nat) : unequal «shmuel-(amora)» a b False ∧ ¬unequal «shmuel-(amora)» a b True ↔ a≠b := by
  unfold unequal at *
  grind

theorem level (a b k : Nat) (a1 : a≤b) : ¬unequal «shmuel-(amora)» (a+k) b False ↔ k=b-a := by
  unfold unequal at *
  grind

end Talmud.HouseholdLots
