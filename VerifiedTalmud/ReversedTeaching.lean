import VerifiedTalmud.Catalog

namespace Talmud.ReversedTeaching
open Catalog
set_option autoImplicit false

def reports (p : Person) (r s k : Prop) := p=«rav-huna» ∧ (k ↔ (s ↔ ¬r))

theorem substance (r s k : Prop) (x : reports «rav-huna» r s k) (h : r) : (k ↔ ¬s) ∧ ¬(s ↔ k) := by
  unfold reports at *
  grind

theorem cancel (r s k : Prop) (x : reports «rav-huna» r s k) : reports «rav-huna» (¬r) (¬s) k ∧ ¬(reports «rav-huna» (¬r) s k) := by
  unfold reports at *
  grind

end Talmud.ReversedTeaching
