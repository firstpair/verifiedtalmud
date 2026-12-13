import VerifiedTalmud.Catalog

namespace Talmud.UpperFloorGap
open Catalog
set_option autoImplicit false

def breakage (p : Person) (n d : Nat) := (p=«rav» ∧ n<2*d) ∨ (p=«shmuel-(amora)» ∧ 4≤d)

theorem strip (n d : Nat) : (breakage «shmuel-(amora)» n d ∧ ¬breakage «rav» n d) ↔ 4≤d ∧ 2*d≤n := by
  have distinct : «rav» ≠ «shmuel-(amora)» := by decide
  unfold breakage at *
  grind

theorem order (n d : Nat) (h : 6≤n) (k : breakage «rav» n d) : breakage «shmuel-(amora)» n d ∧ 4≤d := by
  have distinct : «rav» ≠ «shmuel-(amora)» := by decide
  unfold breakage at *
  grind

end Talmud.UpperFloorGap
