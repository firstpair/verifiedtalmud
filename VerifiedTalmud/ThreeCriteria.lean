import VerifiedTalmud.Catalog

namespace Talmud.ThreeCriteria
open Catalog
set_option autoImplicit false

def near (a i p : Prop) := (a ∧ i ∧ p)

theorem oneRepair (a i p : Prop) : (¬ near True i p ∧ ¬ near a True p ∧ ¬ near a i True) ↔ (¬(a ∧ i) ∧ ¬(i ∧ p) ∧ ¬(a ∧ p)) := by
  unfold near at *
  grind

theorem twoShare (a i p : Prop) (x : ¬ near a i p) (y : a) : (near a True p ↔ p) ∧ (near a i True ↔ i) ∧ ¬(near a True p ∧ near a i True) := by
  unfold near at *
  grind

end Talmud.ThreeCriteria
