import VerifiedTalmud.Catalog

namespace Talmud.ElderHonor
open Catalog
set_option autoImplicit false

def rose (p : Person) (e s r : Prop) := p=«rabbi-meir» ∧ (e ∧ ¬s ∧ r)

theorem necessity (e s r : Prop) (x : rose «rabbi-meir» e s r) : ¬(r → s) ∧ ¬(e → s) := by
  unfold rose at *
  grind

theorem sufficiency (e s r : Prop) (x : rose «rabbi-meir» e s r) : (e → r) ∧ ¬rose «rabbi-meir» e s (¬r) ∧ ¬(¬s → ¬r) := by
  unfold rose at *
  grind

end Talmud.ElderHonor
