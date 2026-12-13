import VerifiedTalmud.Catalog

namespace Talmud.ConditionalPhrase
open Catalog
set_option autoImplicit false

def forms (p : Person) (t i v : Prop) := p=«rabbi-yudan» ∧ (t ∧ (v ↔ i))

theorem distinguish (t i v : Prop) (h : forms «rabbi-yudan» t i v) : ¬forms «rabbi-yudan» t (¬i) v ∧ forms «rabbi-yudan» t (¬i) (¬v) := by
  unfold forms at *
  grind

theorem insufficient (v : Prop) : ¬(forms «rabbi-yudan» True True v ∧ forms «rabbi-yudan» True False v) ∧ (forms «rabbi-yudan» True False v ↔ ¬v) := by
  unfold forms at *
  grind

end Talmud.ConditionalPhrase
