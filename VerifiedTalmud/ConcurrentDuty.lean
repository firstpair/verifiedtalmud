import VerifiedTalmud.Catalog

namespace Talmud.ConcurrentDuty
open Catalog
set_option autoImplicit false

def concurrent (p : Person) (a b : Nat) := p=«rav-ashi» ∧ (a=b)

theorem delay (a b k : Nat) (x : concurrent «rav-ashi» a b) : concurrent «rav-ashi» a (b+k) ↔ k=0 := by
  unfold concurrent at *
  grind

theorem offset (a b j k : Nat) (x : concurrent «rav-ashi» a b) : concurrent «rav-ashi» (a+j) (b+k) ↔ j=k := by
  unfold concurrent at *
  grind

end Talmud.ConcurrentDuty
