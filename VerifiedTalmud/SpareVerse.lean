import VerifiedTalmud.Catalog

namespace Talmud.SpareVerse
open Catalog
set_option autoImplicit false

def allocation (w s v : Nat) := (w=2 ∧ s=2 ∧ v=5)

theorem spare (w s v : Nat) (h : allocation w s v) : v-(w+s)=1 ∧ w+s<v := by
  unfold allocation at *
  grind

theorem limit (w s v k : Nat) (h : allocation w s v) (a : w+s+k<v) : k=0 ∧ v=w+s+1 := by
  unfold allocation at *
  grind

end Talmud.SpareVerse
