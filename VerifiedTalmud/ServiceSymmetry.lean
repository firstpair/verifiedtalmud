import VerifiedTalmud.Catalog

namespace Talmud.ServiceSymmetry
open Catalog
set_option autoImplicit false

def challenge (p : Person) (s i : Prop) := p=«abaye» ∧ ((s → i) ∧ (i → s))

theorem bothDirections (s i : Prop) (x : s ↔ ¬i) : ¬ challenge «abaye» s i ∧ ¬ challenge «abaye» i s := by
  unfold challenge at *
  grind

theorem repair (s i : Prop) (x : s ↔ ¬i) : ((challenge «abaye» s False ↔ i) ∧ (challenge «abaye» True i ↔ i)) ∧ (challenge «abaye» s s ∧ challenge «abaye» i i) := by
  unfold challenge at *
  grind

end Talmud.ServiceSymmetry
