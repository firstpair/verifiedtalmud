import VerifiedTalmud.Catalog

namespace Talmud.SealMaterial
open Catalog
set_option autoImplicit false

def ring (p : Person) (r s i : Prop) := p=«rabbi-nehemiyah» ∧ ((r ↔ ¬s) ∧ (i ↔ s))

theorem contrast (r s i : Prop) (x : ring «rabbi-nehemiyah» r s i) : (i ↔ ¬r) ∧ ¬(i ↔ r) := by
  unfold ring at *
  grind

theorem swap (r s i : Prop) (x : ring «rabbi-nehemiyah» r s i) : ring «rabbi-nehemiyah» s r (¬i) ∧ ¬ring «rabbi-nehemiyah» s r i := by
  unfold ring at *
  grind

end Talmud.SealMaterial
