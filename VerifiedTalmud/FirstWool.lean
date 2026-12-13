import VerifiedTalmud.Catalog

namespace Talmud.FirstWool
open Catalog
set_option autoImplicit false

def mixture (p : Person) (f o : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (f<o)

theorem capacity (f o k : Nat) (x : mixture «rabbi-yochanan-b-napacha» f o) : (mixture «rabbi-yochanan-b-napacha» (f+k) o ↔ k<o-f) ∧ mixture «rabbi-yochanan-b-napacha» (f+k) (o+k) := by
  unfold mixture at *
  grind

theorem pool (f o a b : Nat) (x : mixture «rabbi-yochanan-b-napacha» f o) (y : mixture «rabbi-yochanan-b-napacha» a b) : mixture «rabbi-yochanan-b-napacha» (f+a) (o+b) ∧ f+a+2≤o+b := by
  unfold mixture at *
  grind

end Talmud.FirstWool
