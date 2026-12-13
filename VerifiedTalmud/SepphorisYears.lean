import VerifiedTalmud.Catalog

namespace Talmud.SepphorisYears
open Catalog
set_option autoImplicit false

def parallel (p : Person) (j s b : Nat) := p=«jacob» ∧ (j=17 ∧ s=j ∧ b+13≤s)

theorem outside (j s b : Nat) (x : parallel «jacob» j s b) : b≤4 ∧ (s-(b+13))+b=4 := by
  unfold parallel at *
  grind

theorem center (j s b : Nat) (x : parallel «jacob» j s b) : (b=s-(b+13) ↔ b=2) ∧ b≤8 ∧ 8<b+13 := by
  unfold parallel at *
  grind

end Talmud.SepphorisYears
