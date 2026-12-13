import VerifiedTalmud.Catalog

namespace Talmud.NineUndertakings
open Catalog
set_option autoImplicit false

def adopt (p : Person) (a b n : Nat) := p=«rav-sheshet» ∧ a+b=n

theorem extra (b n : Nat) (a : adopt «rav-sheshet» 6 b n) : (n=9 ↔ b=3) ∧ (6<n ↔ 0<b) := by
  unfold adopt at *
  grind

theorem unique (a b c d n : Nat) (x : adopt «rav-sheshet» a b n) (y : adopt «rav-sheshet» c d n) : (a<c ↔ d<b) ∧ c-a=b-d := by
  unfold adopt at *
  grind

end Talmud.NineUndertakings
