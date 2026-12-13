import VerifiedTalmud.Catalog

namespace Talmud.DawnSequence
open Catalog
set_option autoImplicit false

def stages (p : Person) (a b c d e : Nat) := p=«rabbi-chiyya» ∧ (a<b ∧ b<c ∧ c<d ∧ d<e)

theorem spacing (a b c d e : Nat) (x : stages «rabbi-chiyya» a b c d e) : a+2≤c ∧ c+2≤e := by
  unfold stages at *
  grind

theorem minimum (a b c d e : Nat) (x : stages «rabbi-chiyya» a b c d e) (y : e=a+4) : b=a+1 ∧ c=a+2 ∧ d=a+3 := by
  unfold stages at *
  grind

end Talmud.DawnSequence
