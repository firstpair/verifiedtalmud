import VerifiedTalmud.Catalog

namespace Talmud.AsherChallenge
open Catalog
set_option autoImplicit false

def reading (p : Person) (a c m : Prop) := p=«rava» ∧ ((a → ¬c) ∧ (m → c))

theorem exception (a c m : Prop) (x : reading «rava» a c m) (h : m) : ¬a ∧ c := by
  unfold reading at *
  grind

theorem scope (a m : Prop) : (reading «rava» a True m ∨ reading «rava» a False m) ↔ ¬(a ∧ m) := by
  unfold reading at *
  grind

end Talmud.AsherChallenge
