import VerifiedTalmud.Catalog

namespace Talmud.ReducedDocument
open Catalog
set_option autoImplicit false

def reduction (p : Person) (f c r : Nat) := p=«rav-zera» ∧ (f=200 ∧ c=100 ∧ c+r=f)

theorem gap (f c r : Nat) (x : reduction «rav-zera» f c r) : r=c ∧ 2*c=f ∧ 0<r := by
  unfold reduction at *
  grind

theorem ambiguity (f c r : Nat) (x : reduction «rav-zera» f c r) : c-0=f-r ∧ c≠f ∧ r≠0 := by
  unfold reduction at *
  grind

end Talmud.ReducedDocument
