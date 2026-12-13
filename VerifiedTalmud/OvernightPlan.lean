import VerifiedTalmud.Catalog

namespace Talmud.OvernightPlan
open Catalog
set_option autoImplicit false

def postponement (p : Person) (n d : Nat) (s : Prop) := p=«rav-pappa» ∧ ((s → n<d))

theorem cutoff (n d : Nat) (s : Prop) (x : postponement «rav-pappa» n d s) (q : d≤n) : ¬s ∧ ¬(n<d) := by
  unfold postponement at *
  grind

theorem delay (n d k : Nat) (q : n<d) : (¬postponement «rav-pappa» (n+k) d True ↔ d-n≤k) ∧ postponement «rav-pappa» n d False := by
  unfold postponement at *
  grind

end Talmud.OvernightPlan
