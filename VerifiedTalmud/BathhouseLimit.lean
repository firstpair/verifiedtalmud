import VerifiedTalmud.Catalog

namespace Talmud.BathhouseLimit
open Catalog
set_option autoImplicit false

def permitted (a k : Nat) := (k<a)

theorem stages (a k l : Nat) (x : permitted a l) (h : k≤l) : permitted a k ∧ ¬ permitted a (l+a) := by
  unfold permitted at *
  grind

theorem boundary (a k : Nat) (x : permitted a k) : ¬ permitted a (k+1) ↔ k+1=a := by
  unfold permitted at *
  grind

end Talmud.BathhouseLimit
