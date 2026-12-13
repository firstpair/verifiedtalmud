import VerifiedTalmud.Catalog

namespace Talmud.SpringAdjustment
open Catalog
set_option autoImplicit false

def late (p : Person) (n : Nat) := p=«rav-aha-b-yaakov» ∧ n>14

theorem boundary (n : Nat) : ¬late «rav-aha-b-yaakov» n ∧ late «rav-aha-b-yaakov» (n+1) ↔ n=14 := by
  unfold late at *
  grind

theorem advance (n k : Nat) (x : late «rav-aha-b-yaakov» n) : ¬late «rav-aha-b-yaakov» (n-k) ↔ k≥n-14 := by
  unfold late at *
  grind

end Talmud.SpringAdjustment
