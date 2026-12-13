import VerifiedTalmud.Catalog

namespace Talmud.ClassroomAwe
open Catalog
set_option autoImplicit false

def lesson (p : Person) (j s t : Nat) := p=«rabbah-b-nachmani» ∧ (j<s ∧ s≤t)

theorem shift (j s t : Nat) (x : lesson «rabbah-b-nachmani» j s t) : j+1≤t ∧ ¬lesson «rabbah-b-nachmani» t s j := by
  unfold lesson at *
  grind

theorem gap (j t : Nat) : (∃ s, lesson «rabbah-b-nachmani» j s t ∧ s<t) ↔ j+2≤t := by
  unfold lesson at *
  grind

end Talmud.ClassroomAwe
