import VerifiedTalmud.Catalog

namespace Talmud.WagePriorities
open Catalog
set_option autoImplicit false

def priority (p : Person) (a r : Nat) := p=«rabbi-yose-b-yehudah» ∧ (a<r)

theorem insufficient (a r : Nat) (h : priority «rabbi-yose-b-yehudah» a r) : priority «rabbi-yose-b-yehudah» (a+1) (r+1) ∧ ¬(a+1<0) ∧ 0<a+1 := by
  unfold priority at *
  grind

theorem ordering (a r : Nat) (h : priority «rabbi-yose-b-yehudah» a r) : priority «rabbi-yose-b-yehudah» a (r+1) ∧ r<r+1 ∧ ¬(r+1<r) := by
  unfold priority at *
  grind

end Talmud.WagePriorities
