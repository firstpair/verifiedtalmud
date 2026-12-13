import VerifiedTalmud.Catalog

namespace Talmud.EnclosingWall
open Catalog
set_option autoImplicit false

def length (p : Person) (a b c t : Nat) := p=«rav-huna» ∧ (a+b+c=t)

theorem remainder (a b c t : Nat) (x : length «rav-huna» a b c t) : t-a-b=c ∧ (t>a+b ↔ c>0) := by
  unfold length at *
  grind

theorem partition (a b c t k : Nat) (x : length «rav-huna» a b c t) (q : k≤a) : length «rav-huna» (a-k) (b+k) c t ∧ length «rav-huna» a b (c+k) (t+k) := by
  unfold length at *
  grind

end Talmud.EnclosingWall
