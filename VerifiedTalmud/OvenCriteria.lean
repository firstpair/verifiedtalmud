import VerifiedTalmud.Catalog

namespace Talmud.OvenCriteria
open Catalog
set_option autoImplicit false

def restriction (p : Person) (i o l : Prop) := p=«bar-kappara» ∧ (i ∨ o ∨ l)

theorem extension (i o l : Prop) : restriction «bar-kappara» i o l ∧ ¬(i ∨ o) ↔ l ∧ ¬i ∧ ¬o := by
  unfold restriction at *
  grind

theorem difference (i o l : Prop) : (restriction «bar-kappara» i o l ↔ i ∨ o) ↔ (l → i ∨ o) := by
  unfold restriction at *
  grind

end Talmud.OvenCriteria
