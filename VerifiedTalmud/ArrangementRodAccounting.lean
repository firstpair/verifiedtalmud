import VerifiedTalmud.Catalog

namespace Talmud.ArrangementRodAccounting
open Catalog
set_option autoImplicit false

def removed (a b : Nat) := (a≤14 ∧ b≤14)

theorem total (a b : Nat) (h : removed a b) : a+b=28 ↔ a=14 ∧ b=14 := by
  unfold removed at *
  grind

theorem short (a b : Nat) (h : removed a b) (k : 26≤a+b) : 12≤a ∧ 12≤b ∧ (14-a)+(14-b)=28-(a+b) := by
  unfold removed at *
  grind

end Talmud.ArrangementRodAccounting
