import VerifiedTalmud.Catalog

namespace Talmud.TheftReputation
open Catalog
set_option autoImplicit false

def exceptions (p : Person) (t d c : Prop) := p=«rava» ∧ (c → ¬t ∧ ¬d)

theorem defense (t d c : Prop) (x : exceptions «rava» t d c) (k : c) : ¬t ∧ ¬d := by
  unfold exceptions at *
  grind

theorem reputation (m t : Prop) (x : m) : (exceptions «rava» t False True ∧ ¬(m → t)) ↔ ¬t := by
  unfold exceptions at *
  grind

end Talmud.TheftReputation
