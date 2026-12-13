import VerifiedTalmud.Catalog

namespace Talmud.TravelPartitions
open Catalog
set_option autoImplicit false

def reply (p : Person) (f c b : Prop) := p=«rabbi-yehudah-b-ilai» ∧ ((f ∧ ¬c → b))

theorem objection (f c : Prop) (h : reply «rabbi-yehudah-b-ilai» f c False) (x : ¬c) : ¬f ∧ reply «rabbi-yehudah-b-ilai» False c True := by
  unfold reply at *
  grind

theorem counter (c : Prop) : (reply «rabbi-yehudah-b-ilai» True c False ∧ reply «rabbi-yehudah-b-ilai» False c False) ↔ c := by
  unfold reply at *
  grind

end Talmud.TravelPartitions
