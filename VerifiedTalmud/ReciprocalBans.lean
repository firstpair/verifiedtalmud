import VerifiedTalmud.Catalog

namespace Talmud.ReciprocalBans
open Catalog
set_option autoImplicit false

def counterban (p : Person) (u r : Prop) := p=«rabbi-shimon-b-lakish» ∧ (u ∧ r)

theorem property (u r : Prop) (x : counterban «rabbi-shimon-b-lakish» u r) : ¬counterban «rabbi-shimon-b-lakish» (¬u) r ∧ ¬counterban «rabbi-shimon-b-lakish» u (¬r) := by
  unfold counterban at *
  grind

theorem limit (u r : Prop) (x : ¬counterban «rabbi-shimon-b-lakish» u r) (h : r) : ¬u ∧ ¬counterban «rabbi-shimon-b-lakish» u True := by
  unfold counterban at *
  grind

end Talmud.ReciprocalBans
