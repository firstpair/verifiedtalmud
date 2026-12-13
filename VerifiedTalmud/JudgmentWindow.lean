import VerifiedTalmud.Catalog

namespace Talmud.JudgmentWindow
open Catalog
set_option autoImplicit false

def judgment (p : Person) (i j d : Nat) := p=«rav» ∧ (i≤j ∧ j<d)

theorem room (i j d : Nat) (x : judgment «rav» i j d) : 0<d-i ∧ j-i<d-i := by
  unfold judgment at *
  grind

theorem instant (i j d : Nat) (x : judgment «rav» i j d) (h : d=i+1) : j=i ∧ ¬judgment «rav» i (j+1) d := by
  unfold judgment at *
  grind

end Talmud.JudgmentWindow
