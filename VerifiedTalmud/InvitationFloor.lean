import VerifiedTalmud.Catalog

namespace Talmud.InvitationFloor
open Catalog
set_option autoImplicit false

def egg (p : Person) (o e x : Nat) := p=«rabbi-yehudah-b-ilai» ∧ (0<o ∧ o<e ∧ e≤x)

theorem interval (o e x : Nat) (a : 0<o) (b : o<e) : (o≤x ∧ ¬egg «rabbi-yehudah-b-ilai» o e x) ↔ o≤x ∧ x<e := by
  unfold egg at *
  grind

theorem topup (o e x d : Nat) (a : 0<o) (b : o<e) (c : o≤x) (n : ¬egg «rabbi-yehudah-b-ilai» o e x) : (egg «rabbi-yehudah-b-ilai» o e (x+d) ↔ e-x≤d) ∧ e-x≤e-o := by
  unfold egg at *
  grind

end Talmud.InvitationFloor
