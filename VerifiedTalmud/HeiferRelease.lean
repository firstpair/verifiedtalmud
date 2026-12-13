import VerifiedTalmud.Catalog

namespace Talmud.HeiferRelease
open Catalog
set_option autoImplicit false

def restricted (p : Person) (d t : Nat) := p=«rabbi-yannai» ∧ (d≤t)

theorem bracket (d a b : Nat) (x : ¬restricted «rabbi-yannai» d a) (y : restricted «rabbi-yannai» d b) : a<b ∧ b-a=(d-a)+(b-d) := by
  unfold restricted at *
  grind

theorem locate (d a : Nat) : (¬restricted «rabbi-yannai» d a ∧ restricted «rabbi-yannai» d (a+1)) ↔ d=a+1 := by
  unfold restricted at *
  grind

end Talmud.HeiferRelease
