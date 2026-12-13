import VerifiedTalmud.Catalog

namespace Talmud.MessengerPremium
open Catalog
set_option autoImplicit false

def award (speaker first second : Person) (boys girls pairs amount : Nat) :=
  (speaker = first ∨ speaker = second) ∧ amount = 2*boys + girls + pairs

theorem premium (p : Person) (b g t x : Nat)
    (h : award p «rabbi-mana-(i)» «rabbi-mana-(ii)» b g t x) :
    x - (b+g+t) = b ∧ 2*(b+g+t)-x=g+t := by
  unfold award at *
  grind

theorem ambiguity (p : Person) (b g t x : Nat)
    (h : award p «rabbi-mana-(i)» «rabbi-mana-(ii)» b g t x) (n : 0<g) :
    award p «rabbi-mana-(i)» «rabbi-mana-(ii)» b (g-1) (t+1) x ∧ (g-1)+(t+1)=g+t := by
  unfold award at *
  grind

end Talmud.MessengerPremium
