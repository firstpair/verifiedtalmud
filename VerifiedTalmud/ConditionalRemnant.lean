import VerifiedTalmud.Catalog

namespace Talmud.ConditionalRemnant
open Catalog
set_option autoImplicit false

def satisfied (p : Person) (r : Nat) (a : Prop) := p=«rav-huna» ∧ (0<r → a)

theorem distinction (r : Nat) (a : Prop) : (satisfied «rav-huna» r a ∧ ¬(0<r ∧ a)) ↔ r=0 := by
  unfold satisfied at *
  grind

theorem increase (r s : Nat) (a : Prop) (x : satisfied «rav-huna» r a) (y : ¬ satisfied «rav-huna» s a) : r=0 ∧ 0<s ∧ ¬a := by
  unfold satisfied at *
  grind

end Talmud.ConditionalRemnant
