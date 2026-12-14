import VerifiedTalmud.Catalog

namespace Talmud.PairedCapacity
open Catalog
set_option autoImplicit false

def space (p : Person) (h a : Nat) := p=«rabbi-shmuel-b-yitzhak» ∧ (2≤h ∧ 2≤a)

theorem twoPairs (h a : Nat) (x : space «rabbi-shmuel-b-yitzhak» h a) : 2≤min h a ∧ 4≤h+a := by
  unfold space at *
  grind

theorem distribution (h a : Nat) (k : h+a=4) : space «rabbi-shmuel-b-yitzhak» h a ↔ h=a := by
  unfold space at *
  grind

end Talmud.PairedCapacity
