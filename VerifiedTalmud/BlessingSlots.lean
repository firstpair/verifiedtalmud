import VerifiedTalmud.Catalog

namespace Talmud.BlessingSlots
open Catalog
set_option autoImplicit false

def spoken (p : Person) (b a : Nat) := p=«rabbi-yehudah-b-ilai» ∧ (b=2 ∧ a=2)

theorem extra (b a : Nat) (h : spoken «rabbi-yehudah-b-ilai» b a) : b+(a-1)=3 ∧ b>a-1 := by
  unfold spoken at *
  grind

theorem recover (b a q r : Nat) (h : spoken «rabbi-yehudah-b-ilai» b a) (u : q≤b) (v : r≤a-1) (k : q+r=3) : q=2 ∧ r=1 := by
  unfold spoken at *
  grind

end Talmud.BlessingSlots
