import VerifiedTalmud.Catalog

namespace Talmud.MercyInterval
open Catalog
set_option autoImplicit false

def order (p : Person) (n r j : Nat) := p=«rabbi-shimon-b-lakish» ∧ (n<r ∧ r<j)

theorem priority (n r j : Nat) (x : order «rabbi-shimon-b-lakish» n r j) : n+2≤j ∧ n<j := by
  unfold order at *
  grind

theorem limits (n r j : Nat) (x : order «rabbi-shimon-b-lakish» n r j) : ¬order «rabbi-shimon-b-lakish» n j r ∧ j-n=(r-n)+(j-r) := by
  unfold order at *
  grind

end Talmud.MercyInterval
