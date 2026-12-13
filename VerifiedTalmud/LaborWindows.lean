import VerifiedTalmud.Catalog

namespace Talmud.LaborWindows
open Catalog
set_option autoImplicit false

def window (p : Person) (s : Prop) (n : Nat) := p=«rav-chisda» ∧ ((s ∧ n≤50) ∨ (¬s ∧ n≤40))

theorem sensitive (n : Nat) : (window «rav-chisda» True n ∧ ¬window «rav-chisda» False n) ↔ 40<n ∧ n≤50 := by
  unfold window at *
  grind

theorem extend (n k : Nat) (x : window «rav-chisda» False n) : window «rav-chisda» True (n+k) ↔ k≤10+(40-n) := by
  unfold window at *
  grind

end Talmud.LaborWindows
