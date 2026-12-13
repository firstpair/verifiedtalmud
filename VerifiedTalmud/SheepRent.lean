import VerifiedTalmud.Catalog

namespace Talmud.SheepRent
open Catalog
set_option autoImplicit false

def rent (l s f : Nat) := (l+s=100 ∧ f=l+s)

theorem exposure (l s f : Nat) (x : rent l s f) : f=100 ∧ f-s=l := by
  unfold rent at *
  grind

theorem independence (l s f a b g : Nat) (x : rent l s f) (y : rent a b g) : f=g ∧ (l>a ↔ s<b) := by
  unfold rent at *
  grind

end Talmud.SheepRent
