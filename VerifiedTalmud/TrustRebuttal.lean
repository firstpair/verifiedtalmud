import VerifiedTalmud.Catalog

namespace Talmud.TrustRebuttal
open Catalog
set_option autoImplicit false

def trust (p : Person) (k c r : Prop) := p=«shmuel-(amora)» ∧ ((r ↔ ¬k ∧ ¬c))

theorem exception (k c r : Prop) (h : trust «shmuel-(amora)» k c r) (a : ¬k) : (¬r ↔ c) ∧ (r → ¬c) := by
  unfold trust at *
  grind

theorem newEvidence (k c r : Prop) (h : trust «shmuel-(amora)» k c r) : (trust «shmuel-(amora)» k (¬c) r ↔ k) := by
  unfold trust at *
  grind

end Talmud.TrustRebuttal
