import VerifiedTalmud.Catalog

namespace Talmud.SmallDispute
open Catalog
set_option autoImplicit false

def repair (p : Person) (a b d x y : Nat) := p=«rabbi-hama-b-r-hanina» ∧ (d≤a ∧ x=a-d ∧ y=b+d)

theorem conserve (a b d x y : Nat) (h : repair «rabbi-hama-b-r-hanina» a b d x y) : x+y=a+b ∧ a-x=y-b := by
  unfold repair at *
  grind

theorem restore (a b d x y k : Nat) (h : repair «rabbi-hama-b-r-hanina» a b d x y) : (x+k=a ∧ y-k=b) ↔ k=d := by
  unfold repair at *
  grind

end Talmud.SmallDispute
