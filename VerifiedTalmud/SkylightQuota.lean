import VerifiedTalmud.Catalog

namespace Talmud.SkylightQuota
open Catalog
set_option autoImplicit false

def quota (p : Person) (k n : Nat) := p=«rav-zera» ∧ (k=4 ∨ k=5) ∧ n≤k

theorem robust (n : Nat) : quota «rav-zera» 4 n ∧ quota «rav-zera» 5 n ↔ n≤4 := by
  unfold quota at *
  grind

theorem sensitive (n k : Nat) (x : quota «rav-zera» k n) : (¬quota «rav-zera» 4 n ↔ n=5) ∧ n≤5 := by
  unfold quota at *
  grind

end Talmud.SkylightQuota
