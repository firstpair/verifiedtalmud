import VerifiedTalmud.Catalog

namespace Talmud.RainAnnouncement
open Catalog
set_option autoImplicit false

def observed (p : Person) (s m l : Nat) := p=«rabbi-yehoshua-b-hananyah» ∧ (s≤l ∧ m<s)

theorem late (s m l : Nat) (x : observed «rabbi-yehoshua-b-hananyah» s m l) : m<l ∧ ¬observed «rabbi-yehoshua-b-hananyah» m m l := by
  unfold observed at *
  grind

theorem unique (s m : Nat) (x : observed «rabbi-yehoshua-b-hananyah» s m (m+1)) : s=m+1 ∧ ¬observed «rabbi-yehoshua-b-hananyah» (s+1) m (m+1) := by
  unfold observed at *
  grind

end Talmud.RainAnnouncement
