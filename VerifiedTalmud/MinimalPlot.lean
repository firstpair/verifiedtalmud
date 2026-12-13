import VerifiedTalmud.Catalog

namespace Talmud.MinimalPlot
open Catalog
set_option autoImplicit false

def land (p : Person) (k : Nat) := p=«rabbi-akiva» ∧ (0<k)

theorem joint (a b : Nat) : land «rabbi-akiva» (a+b) ↔ land «rabbi-akiva» a ∨ land «rabbi-akiva» b := by
  unfold land at *
  grind

theorem reserve (a b : Nat) (x : b≤a) : (land «rabbi-akiva» (a-b) ↔ b<a) ∧ (land «rabbi-akiva» b ∧ land «rabbi-akiva» (a-b) → 2≤a) := by
  unfold land at *
  grind

end Talmud.MinimalPlot
