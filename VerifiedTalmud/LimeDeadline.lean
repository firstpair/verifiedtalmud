import VerifiedTalmud.Catalog

namespace Talmud.LimeDeadline
open Catalog
set_option autoImplicit false

def benefit (p : Person) (t d e : Nat) := p=«rabbi-yehudah-b-ilai» ∧ (t+d≤e)

theorem remaining (t d e : Nat) (x : t≤e) : benefit «rabbi-yehudah-b-ilai» t d e ↔ d≤e-t := by
  unfold benefit at *
  grind

theorem delay (t d e k : Nat) (x : benefit «rabbi-yehudah-b-ilai» t d e) : ¬benefit «rabbi-yehudah-b-ilai» (t+k) d e ↔ e-(t+d)<k := by
  unfold benefit at *
  grind

end Talmud.LimeDeadline
