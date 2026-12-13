import VerifiedTalmud.Catalog

namespace Talmud.FinalLeaven
open Catalog
set_option autoImplicit false

def leaven (p : Person) (l : Prop) (a b s : Nat) := p=«rabbi-eliezer-b-hyrcanus» ∧ (a<s ∧ b<s ∧ s≤a+b ∧ l)

theorem order (a b s : Nat) (x : leaven «rabbi-eliezer-b-hyrcanus» True a b s) : ¬ leaven «rabbi-eliezer-b-hyrcanus» False a b s ∧ 0<a ∧ 0<b := by
  unfold leaven at *
  grind

theorem minimum (a b s : Nat) (x : leaven «rabbi-eliezer-b-hyrcanus» True a b s) : s-b≤a ∧ s-a≤b ∧ ¬(s≤a) := by
  unfold leaven at *
  grind

end Talmud.FinalLeaven
