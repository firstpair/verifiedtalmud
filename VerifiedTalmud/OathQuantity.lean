import VerifiedTalmud.Catalog

namespace Talmud.OathQuantity
open Catalog
set_option autoImplicit false

def sameAmount (p : Person) (a b : Nat) := p=«rav-pappa» ∧ (a=b)

theorem alternatives (a b : Nat) (h : ¬ sameAmount «rav-pappa» a b) : (b<a ↔ ¬a<b) ∧ (a<b ↔ ¬b<a) := by
  unfold sameAmount at *
  grind

theorem portions (a b c : Nat) (x : 0<b) (y : 0<c) (z : sameAmount «rav-pappa» a (b+c)) : ¬ sameAmount «rav-pappa» a b ∧ ¬ sameAmount «rav-pappa» a c ∧ ¬ sameAmount «rav-pappa» a (a+b) := by
  unfold sameAmount at *
  grind

end Talmud.OathQuantity
