import VerifiedTalmud.Catalog

namespace Talmud.FatherFamily
open Catalog
set_option autoImplicit false

def family (p : Person) (f k : Prop) := p=«rava» ∧ ((k ↔ f))

theorem maternal (f m k : Prop) (x : family «rava» f k) (h : m) (y : ¬f) : ¬k ∧ ¬(m → k) := by
  unfold family at *
  grind

theorem overlap (f m k : Prop) (x : family «rava» f k) (h : f ∧ m) : k ∧ ¬(k → ¬m) := by
  unfold family at *
  grind

end Talmud.FatherFamily
