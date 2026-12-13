import VerifiedTalmud.Catalog

namespace Talmud.FermentationWindow
open Catalog
set_option autoImplicit false

def fresh (d t : Nat) := (d≤t ∧ t<d+3)

theorem interval (d t : Nat) (h : fresh d t) : t-d≤2 ∧ ¬fresh d (t+3) := by
  unfold fresh at *
  grind

theorem adjacent (d t : Nat) : (fresh d t ∧ ¬fresh d (t+1)) ↔ t=d+2 := by
  unfold fresh at *
  grind

end Talmud.FermentationWindow
