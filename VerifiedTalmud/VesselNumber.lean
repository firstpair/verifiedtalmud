import VerifiedTalmud.Catalog

namespace Talmud.VesselNumber
open Catalog
set_option autoImplicit false

def vessels (p : Person) (n : Nat) (a b : Prop) := p=«rabbi-abun-jerusalem» ∧ ((n=2 ∨ n=3) ∧ (a ↔ n≠3) ∧ b)

theorem contrast (n : Nat) (a b : Prop) (x : vessels «rabbi-abun-jerusalem» n a b) : (a ↔ n=2) ∧ (b ∧ ¬a ↔ n=3) := by
  unfold vessels at *
  grind

theorem increase (a b : Prop) (x : vessels «rabbi-abun-jerusalem» 2 a b) : vessels «rabbi-abun-jerusalem» 3 (¬a) b ∧ ¬vessels «rabbi-abun-jerusalem» 3 a b := by
  unfold vessels at *
  grind

end Talmud.VesselNumber
