import VerifiedTalmud.Catalog

namespace Talmud.CeremonyEnds
open Catalog
set_option autoImplicit false

def reconcile (p : Person) (a b c : Prop) := p=«rabbi-abahu» ∧ (a ∧ ¬c ∧ (a ↔ b))

theorem endpoints (a b c : Prop) (x : reconcile «rabbi-abahu» a b c) : (a ↔ b) ∧ ¬(b ↔ c) ∧ ¬reconcile «rabbi-abahu» a b b := by
  unfold reconcile at *
  grind

theorem shift (a c : Prop) : (reconcile «rabbi-abahu» a True c ∧ ¬reconcile «rabbi-abahu» a False c) ↔ a ∧ ¬c := by
  unfold reconcile at *
  grind

end Talmud.CeremonyEnds
