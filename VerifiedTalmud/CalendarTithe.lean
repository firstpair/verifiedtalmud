import VerifiedTalmud.Catalog

namespace Talmud.CalendarTithe
open Catalog
set_option autoImplicit false

def year (p : Person) (b w y : Nat) := p=«rav-huna» ∧ (b≤w ∧ w<y)

theorem remaining (b w y : Nat) (x : year «rav-huna» b w y) : (w-b)+(y-w)=y-b ∧ (y-w<y-b ↔ b<w) := by
  unfold year at *
  grind

theorem shift (b w y k : Nat) (h : year «rav-huna» b w y) : (year «rav-huna» b (w+k) y ↔ k<y-w) ∧ (y-b=y-w ↔ b=w) := by
  unfold year at *
  grind

end Talmud.CalendarTithe
