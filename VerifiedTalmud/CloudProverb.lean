import VerifiedTalmud.Catalog

namespace Talmud.CloudProverb
open Catalog
set_option autoImplicit false

def reconcile (p : Person) (t f r : Prop) := p=«rav-pappa» ∧ ((t → r) ∧ (f → ¬r))

theorem objection (t f : Prop) : (¬ reconcile «rav-pappa» t f True ∧ ¬ reconcile «rav-pappa» t f False) ↔ t ∧ f := by
  unfold reconcile at *
  grind

theorem resolution (t f r : Prop) (h : reconcile «rav-pappa» t f r) (k : t ∨ f) : (r ↔ t) ∧ (¬r ↔ f) := by
  unfold reconcile at *
  grind

end Talmud.CloudProverb
