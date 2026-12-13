import VerifiedTalmud.Catalog

namespace Talmud.ReadersTen
open Catalog
set_option autoImplicit false

def praised (p : Person) (n : Nat) := p=«rava» ∧ n=4

theorem existence (a b c : Nat) (x : 3≤a) (y : 3≤b) (z : 3≤c) (t : a+b+c=10) : praised «rava» a ∨ praised «rava» b ∨ praised «rava» c := by
  unfold praised at *
  grind

theorem excess (a b c : Nat) (x : praised «rava» a) (y : praised «rava» b) (z : 3≤c) : 10 < a+b+c := by
  unfold praised at *
  grind

end Talmud.ReadersTen
