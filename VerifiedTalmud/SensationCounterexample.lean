import VerifiedTalmud.Catalog

namespace Talmud.SensationCounterexample
open Catalog
set_option autoImplicit false

def reply (p : Person) (s r u h : Prop) := p=«rabbi-meir» ∧ (s ∧ (r ↔ h) ∧ (u ↔ s ∧ r))

theorem objection (s r u h : Prop) (x : reply «rabbi-meir» s r u h) (k : ¬u) : s ∧ ¬h ∧ ¬r ∧ ¬(s → u) := by
  unfold reply at *
  grind

theorem pair (s r t u v : Prop) (x : reply «rabbi-meir» s r u True) (y : reply «rabbi-meir» s t v False) : u ∧ ¬v ∧ ¬(r ↔ t) ∧ (u → s) := by
  unfold reply at *
  grind

end Talmud.SensationCounterexample
