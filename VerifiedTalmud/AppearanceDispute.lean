import VerifiedTalmud.Catalog

namespace Talmud.AppearanceDispute
open Catalog
set_option autoImplicit false

def profiles (p : Person) (r o z : Prop) := p=«rabbi-meir» ∧ ((r ∧ o ∧ z) ∨ (¬r ∧ ¬o ∧ ¬z))

theorem conflict (r o z : Prop) (a : r ↔ ¬o) : ¬profiles «rabbi-meir» r o z ∧ ¬profiles «rabbi-meir» r o (¬z) := by
  unfold profiles at *
  grind

theorem complete (r o z : Prop) (h : profiles «rabbi-meir» r o z) : (r ↔ z) ∧ (o ↔ z) ∧ ¬profiles «rabbi-meir» r o (¬z) := by
  unfold profiles at *
  grind

end Talmud.AppearanceDispute
