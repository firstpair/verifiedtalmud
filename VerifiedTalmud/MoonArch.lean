import VerifiedTalmud.Catalog

namespace Talmud.MoonArch
open Catalog
set_option autoImplicit false

def window (p : Person) (d : Nat) := p=«rav-yehudah-b-yechezkel» ∧ (1≤d ∧ d≤7)

theorem extension (d : Nat) : (1≤d ∧ d≤16 ∧ ¬window «rav-yehudah-b-yechezkel» d) ↔ 8≤d ∧ d≤16 := by
  unfold window at *
  grind

theorem delay (d k : Nat) (x : window «rav-yehudah-b-yechezkel» d) : (¬window «rav-yehudah-b-yechezkel» (d+k) ∧ d+k≤16) ↔ 7-d<k ∧ k≤16-d := by
  unfold window at *
  grind

end Talmud.MoonArch
