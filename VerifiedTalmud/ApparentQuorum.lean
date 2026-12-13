import VerifiedTalmud.Catalog

namespace Talmud.ApparentQuorum
open Catalog
set_option autoImplicit false

def appearance (p : Person) (n a : Nat) := p=«rav-huna» ∧ (n=9 ∧ a=10)

theorem gap (n a : Nat) (h : appearance «rav-huna» n a) : n<a ∧ n+1=a ∧ a-n=1 := by
  unfold appearance at *
  grind

theorem spacing (n a : Nat) (h : appearance «rav-huna» n a) : ¬appearance «rav-huna» n n ∧ ¬appearance «rav-huna» a a ∧ n<10 := by
  unfold appearance at *
  grind

end Talmud.ApparentQuorum
