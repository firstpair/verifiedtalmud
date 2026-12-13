import VerifiedTalmud.Catalog

namespace Talmud.RetractionReason
open Catalog
set_option autoImplicit false

def recant (e r : Prop) := (e ↔ r)

theorem reconcile (e : Prop) : (recant e True ∨ recant e False) ∧ ¬(recant e True ∧ recant e False) := by
  unfold recant at *
  grind

theorem change (e f r s : Prop) (a : recant e r) (b : recant f s) (x : r) (y : ¬s) : e ∧ ¬f ∧ ¬ recant f r ∧ ¬ recant e s := by
  unfold recant at *
  grind

end Talmud.RetractionReason
