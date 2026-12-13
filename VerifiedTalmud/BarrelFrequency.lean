import VerifiedTalmud.Catalog

namespace Talmud.BarrelFrequency
open Catalog
set_option autoImplicit false

def checks (p : Person) (y a c : Nat) := p=«rebbi-crispus» ∧ (a=y ∧ c=y/3)

theorem gap (y a c : Nat) (x : checks «rebbi-crispus» y a c) : 3*c≤a ∧ a<3*c+3 ∧ (a=c ↔ y=0) := by
  unfold checks at *
  grind

theorem cycle (y a c : Nat) (x : checks «rebbi-crispus» y a c) : checks «rebbi-crispus» (y+3) (a+3) (c+1) ∧ (a+3)-(c+1)=a-c+2 := by
  unfold checks at *
  grind

end Talmud.BarrelFrequency
