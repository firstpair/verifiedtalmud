import VerifiedTalmud.Catalog

namespace Talmud.PerutaRatios
open Catalog
set_option autoImplicit false

def valuation (p : Person) (v : Nat) := p=«rav-dimi» ∧ v=3 ∨ p=«ravin» ∧ v=4

theorem ratio (v w : Nat) (x : valuation «rav-dimi» v) (y : valuation «ravin» w) : 4*v=3*w ∧ v<w := by
  have distinct : «rav-dimi» ≠ «ravin» := by decide
  unfold valuation at *
  grind

theorem gap (v w n : Nat) (x : valuation «rav-dimi» v) (y : valuation «ravin» w) : (v≤n ∧ n<w ↔ n=3) := by
  have distinct : «rav-dimi» ≠ «ravin» := by decide
  unfold valuation at *
  grind

end Talmud.PerutaRatios
