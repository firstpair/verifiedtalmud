import VerifiedTalmud.Catalog

namespace Talmud.CupTraditions
open Catalog
set_option autoImplicit false

def permission (p : Person) (k n : Nat) := p=«rav-ashi» ∧ ((k=2 ∨ k=3) ∧ k≤n ∧ n≤3)

theorem reports (n : Nat) : (permission «rav-ashi» 2 n ∧ ¬permission «rav-ashi» 3 n) ↔ n=2 := by
  unfold permission at *
  grind

theorem agreement (n : Nat) (x : permission «rav-ashi» 3 n) : n=3 ∧ permission «rav-ashi» 2 n := by
  unfold permission at *
  grind

end Talmud.CupTraditions
