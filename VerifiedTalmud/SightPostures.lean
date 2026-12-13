import VerifiedTalmud.Catalog

namespace Talmud.SightPostures
open Catalog
set_option autoImplicit false

def overlooks (p : Person) (a b : Nat) (s : Prop) := p=«rav-pappa» ∧ ((0<a ∨ 0<b) ∧ (s → 0<a ∧ 0<b))

theorem split (a b : Nat) : (overlooks «rav-pappa» a b False ∧ ¬overlooks «rav-pappa» a b True) ↔ ((0<a ∧ b=0) ∨ (a=0 ∧ 0<b)) := by
  unfold overlooks at *
  grind

theorem improve (a b k : Nat) (x : overlooks «rav-pappa» a b True) : overlooks «rav-pappa» (a+k) b True ∧ overlooks «rav-pappa» b a False := by
  unfold overlooks at *
  grind

end Talmud.SightPostures
