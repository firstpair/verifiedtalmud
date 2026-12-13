import VerifiedTalmud.Catalog

namespace Talmud.HostelRemoval
open Catalog
set_option autoImplicit false

def inn (p : Person) (n : Nat) (d r : Prop) := p=«rabbi-yaakov-b-acha» ∧ ((d ↔ n>30) ∧ (n≤30 → ¬r))

theorem boundary (n : Nat) (d r : Prop) (x : inn «rabbi-yaakov-b-acha» n d r) : (¬d ↔ n≤30) ∧ (r → d) := by
  unfold inn at *
  grind

theorem extension (n m : Nat) (d r a b : Prop) (x : inn «rabbi-yaakov-b-acha» n d r) (y : inn «rabbi-yaakov-b-acha» (n+m) a b) : (d → a) ∧ (¬d ∧ a ↔ n≤30 ∧ 30<n+m) := by
  unfold inn at *
  grind

end Talmud.HostelRemoval
