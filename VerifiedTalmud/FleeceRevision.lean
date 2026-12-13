import VerifiedTalmud.Catalog

namespace Talmud.FleeceRevision
open Catalog
set_option autoImplicit false

def first (p : Person) (i m : Prop) := p=«rava» ∧ (m ↔ i)

theorem objection (i m : Prop) (a : first «rava» i m) (b : ¬m) : ¬i ∧ ¬first «rava» True m := by
  unfold first at *
  grind

theorem compare (i m : Prop) (x : first «rava» i m) : (first «rava» (¬i) (¬m)) ∧ ¬first «rava» (¬i) m := by
  unfold first at *
  grind

end Talmud.FleeceRevision
