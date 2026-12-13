import VerifiedTalmud.Catalog

namespace Talmud.ReaderPace
open Catalog
set_option autoImplicit false

def reach (p : Person) (t a r : Nat) := p=«rebbi-mattaniah» ∧ (t≤a+r)

theorem thirds (t : Nat) (h : 0<t) : ¬reach «rebbi-mattaniah» t (t/3) (t/3) := by
  unfold reach at *
  grind

theorem pace (t u a r : Nat) : (reach «rebbi-mattaniah» t a r ∧ ¬ reach «rebbi-mattaniah» u a r) ↔ t≤a+r ∧ a+r<u := by
  unfold reach at *
  grind

end Talmud.ReaderPace
