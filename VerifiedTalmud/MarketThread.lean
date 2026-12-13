import VerifiedTalmud.Catalog

namespace Talmud.MarketThread
open Catalog
set_option autoImplicit false

def override (p : Person) (w l n : Prop) := p=«rabbi-shimon-b-lakish» ∧ (w ∧ ¬l ∧ ¬n)

theorem linen (w n : Prop) : (override «rabbi-shimon-b-lakish» w False n ∧ ¬override «rabbi-shimon-b-lakish» w True n) ↔ w ∧ ¬n := by
  unfold override at *
  grind

theorem alternatives (w l n : Prop) (x : override «rabbi-shimon-b-lakish» w l n) : ¬override «rabbi-shimon-b-lakish» w (¬l) n ∧ ¬override «rabbi-shimon-b-lakish» w l (¬n) ∧ override «rabbi-shimon-b-lakish» w n l := by
  unfold override at *
  grind

end Talmud.MarketThread
