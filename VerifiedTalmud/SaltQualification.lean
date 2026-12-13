import VerifiedTalmud.Catalog

namespace Talmud.SaltQualification
open Catalog
set_option autoImplicit false

def strong (p : Person) (s e : Prop) := p=«rava» ∧ s ∧ ¬e

theorem qualification (s e : Prop) : s ∧ ¬strong «rava» s e ↔ s ∧ e := by
  unfold strong at *
  grind

theorem change (s e : Prop) : ¬(strong «rava» s e ↔ strong «rava» s (¬e)) ↔ s := by
  unfold strong at *
  grind

end Talmud.SaltQualification
