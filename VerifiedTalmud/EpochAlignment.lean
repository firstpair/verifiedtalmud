import VerifiedTalmud.Catalog

namespace Talmud.EpochAlignment
open Catalog
set_option autoImplicit false

def dates (d a : Nat) := (d+400=a ∧ a+3=4231)

theorem epoch (d a : Nat) (x : dates d a) : d=3828 ∧ a=4228 := by
  unfold dates at *
  grind

theorem interval (d a y : Nat) (x : dates d a) : (a<y ∧ y≤4231 ↔ 401≤y-d ∧ y-d≤403) := by
  unfold dates at *
  grind

end Talmud.EpochAlignment
