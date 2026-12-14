import VerifiedTalmud.Catalog

namespace Talmud.AvimiAnnouncementTiming
open Catalog
set_option autoImplicit false

def window (p : Person) (s e : Nat) (c : Prop) := p=«avimi» ∧ (c ∧ e=s+30 ∨ ¬c ∧ e=s+60)

theorem difference (s a b : Nat) (x : window «avimi» s a True) (y : window «avimi» s b False) : b-a=30 ∧ b-a=a-s := by
  unfold window at *
  grind

theorem recover (s t e : Nat) (x : window «avimi» s e True) (y : window «avimi» t e False) : t+30=s ∧ window «avimi» t s True := by
  unfold window at *
  grind

end Talmud.AvimiAnnouncementTiming
