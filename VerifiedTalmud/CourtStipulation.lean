import VerifiedTalmud.Catalog

namespace Talmud.CourtStipulation
open Catalog
set_option autoImplicit false

def late (p : Person) (a d s : Nat) := p=«rav-pappa» ∧ a≤d ∧ d<s

theorem window (a d s : Nat) (x : late «rav-pappa» a d s) : d-a<s-a ∧ a<s := by
  unfold late at *
  grind

theorem move (a d s k : Nat) (h : late «rav-pappa» a d s) : late «rav-pappa» a (d+k) s ↔ k<s-d := by
  unfold late at *
  grind

end Talmud.CourtStipulation
