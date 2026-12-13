import VerifiedTalmud.Catalog

namespace Talmud.WildernessMerit
open Catalog
set_option autoImplicit false

def priority (p : Person) (o s : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (o → s)

theorem exclusionCost (o s : Prop) (x : priority «rabbi-yochanan-b-napacha» o s) (h : ¬s) : ¬o ∧ (o ↔ s) := by
  unfold priority at *
  grind

theorem asymmetric (o s : Prop) (x : priority «rabbi-yochanan-b-napacha» o s) : (¬(s ↔ o) ↔ s ∧ ¬o) ∧ priority «rabbi-yochanan-b-napacha» False True := by
  unfold priority at *
  grind

end Talmud.WildernessMerit
