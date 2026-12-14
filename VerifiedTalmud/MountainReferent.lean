import VerifiedTalmud.Catalog

namespace Talmud.MountainReferent
open Catalog
set_option autoImplicit false

def distinction (p : Person) (g i f : Prop) := p=«abaye» ∧ (i ∧ (f ↔ g))

theorem reconcile (g h i j : Prop) (x : distinction «abaye» g i True) (y : distinction «abaye» h j False) : g ∧ ¬h ∧ i ∧ j := by
  unfold distinction at *
  grind

theorem identify (g i f : Prop) (x : distinction «abaye» g i f) : (distinction «abaye» (¬g) i (¬f)) ∧ ¬(distinction «abaye» (¬g) i f) := by
  unfold distinction at *
  grind

end Talmud.MountainReferent
