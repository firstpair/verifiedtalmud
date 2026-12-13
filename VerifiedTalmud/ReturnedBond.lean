import VerifiedTalmud.Catalog

namespace Talmud.ReturnedBond
open Catalog
set_option autoImplicit false

def forgiven (r s f : Prop) := ((s → (f ↔ r)) ∧ (¬s → f))

theorem dispute (r : Prop) : (forgiven r False True ∧ ¬forgiven r True True) ↔ ¬r := by
  unfold forgiven at *
  grind

theorem decision (r s f : Prop) (h : forgiven r s f) : (¬f ↔ s ∧ ¬r) ∧ (r → f) := by
  unfold forgiven at *
  grind

end Talmud.ReturnedBond
