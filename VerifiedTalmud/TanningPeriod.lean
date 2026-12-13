import VerifiedTalmud.Catalog

namespace Talmud.TanningPeriod
open Catalog
set_option autoImplicit false

def elapsed (p : Person) (t m : Nat) := p=«rabbi-yannai» ∧ 4*m≤t

theorem remaining (t m k : Nat) : elapsed «rabbi-yannai» (t+k) m ↔ 4*m-t≤k := by
  unfold elapsed at *
  grind

theorem sensitivity (t m k : Nat) (x : elapsed «rabbi-yannai» t m) : elapsed «rabbi-yannai» t (m+k) ↔ 4*k≤t-4*m := by
  unfold elapsed at *
  grind

end Talmud.TanningPeriod
