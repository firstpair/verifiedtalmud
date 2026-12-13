import VerifiedTalmud.Catalog

namespace Talmud.MannaSpelling
open Catalog
set_option autoImplicit false

def score (p : Person) (s v : Nat) := p=«rav-nahman-b-yitzhak» ∧ s=40+8+60+80+60+6*v

theorem spelling (s v : Nat) (x : score «rav-nahman-b-yitzhak» s v) : (s=248 ↔ v=0) ∧ (s=254 ↔ v=1) := by
  unfold score at *
  grind

theorem excess (s v : Nat) (x : score «rav-nahman-b-yitzhak» s v) (k : 0<v) : 254≤s ∧ s-248=6*v := by
  unfold score at *
  grind

end Talmud.MannaSpelling
