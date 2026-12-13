import VerifiedTalmud.Catalog

namespace Talmud.TabletRemainders
open Catalog
set_option autoImplicit false

def gain (p : Person) (b w t : Nat) := p=«moses» ∧ (b<t ∧ t≤b+w)

theorem minimum (b w t : Nat) (h : gain «moses» b w t) : 0<t-b ∧ t-b≤w := by
  unfold gain at *
  grind

theorem minimal (b w t : Nat) (h : gain «moses» b w t) (x : ¬gain «moses» b (w-1) t) : w=t-b := by
  unfold gain at *
  grind

end Talmud.TabletRemainders
