import VerifiedTalmud.Catalog

namespace Talmud.ResidualService
open Catalog
set_option autoImplicit false

def residual (p : Person) (n s u : Nat) := p=«rabbi-yose-b-yehudah» ∧ (0<u ∧ s+u≤n)

theorem remainder (n s u : Nat) (x : residual «rabbi-yose-b-yehudah» n s u) : s<n ∧ n-s≥u ∧ ¬residual «rabbi-yose-b-yehudah» n n u := by
  unfold residual at *
  grind

theorem change (n s u k : Nat) (x : residual «rabbi-yose-b-yehudah» n s u) : (residual «rabbi-yose-b-yehudah» n (s+k) u ↔ k≤n-s-u) ∧ residual «rabbi-yose-b-yehudah» (n+k) (s+k) u := by
  unfold residual at *
  grind

end Talmud.ResidualService
