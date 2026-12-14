import VerifiedTalmud.Catalog

namespace Talmud.VineTimeline
open Catalog
set_option autoImplicit false

def future (p : Person) (d m a b : Nat) := p=«rabbi-yehoshua-b-hananyah» ∧ (d<m ∧ d<a ∧ d<b)

theorem reject (d m a b : Nat) (x : future «rabbi-yehoshua-b-hananyah» d m a b) : d+1≤min m (min a b) ∧ ¬future «rabbi-yehoshua-b-hananyah» d m a d := by
  unfold future at *
  grind

theorem earlier (d m a b k : Nat) (x : future «rabbi-yehoshua-b-hananyah» d m a b) (y : k≤d) : future «rabbi-yehoshua-b-hananyah» k b a m ∧ ¬future «rabbi-yehoshua-b-hananyah» d b a k := by
  unfold future at *
  grind

end Talmud.VineTimeline
