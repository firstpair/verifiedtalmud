import VerifiedTalmud.Catalog

namespace Talmud.OuterAccess
open Catalog
set_option autoImplicit false

def passage (p : Person) (i a k : Prop) := p=«rabbi-akiva» ∧ (a ∧ (k ↔ ¬i))

theorem test (i a k : Prop) (h : passage «rabbi-akiva» i a k) : ((a ↔ k) ↔ ¬i) ∧ (¬k → i) := by
  unfold passage at *
  grind

theorem extension (i a k : Prop) (h : passage «rabbi-akiva» i a k) : passage «rabbi-akiva» (¬i) a (¬k) ∧ ¬passage «rabbi-akiva» (¬i) a k := by
  unfold passage at *
  grind

end Talmud.OuterAccess
