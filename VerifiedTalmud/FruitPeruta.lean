import VerifiedTalmud.Catalog

namespace Talmud.FruitPeruta
open Catalog
set_option autoImplicit false

def together (p : Person) (u a b c : Nat) := p=«rava» ∧ u≤a+b+c

theorem last (u a b c : Nat) (x : a+b<u) : together «rava» u a b c ↔ u-(a+b)≤c := by
  unfold together at *
  grind

theorem separate (u a b c : Nat) (h : together «rava» u a b c) (k : a<u ∧ b<u ∧ c<u) : 0<a+b ∧ 0<a+c ∧ 0<b+c ∧ 2≤u := by
  unfold together at *
  grind

end Talmud.FruitPeruta
