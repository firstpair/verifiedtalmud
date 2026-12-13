import VerifiedTalmud.Catalog

namespace Talmud.PlowingShare
open Catalog
set_option autoImplicit false

def partition (p : Person) (n a b : Nat) := p=«rav-yosef-b-chiyya» ∧ (0<n ∧ n≤a ∧ n≤b)

theorem feasible (n t : Nat) (h : 0<n) : (∃ a b, partition «rav-yosef-b-chiyya» n a b ∧ t=a+b) ↔ 2*n≤t := by
  unfold partition
  constructor
  · grind
  · intro z
    exact ⟨n, t-n, by grind⟩

theorem tight (n a b : Nat) (h : partition «rav-yosef-b-chiyya» n a b) (x : a+b≤2*n+1) : a=n ∨ b=n := by
  unfold partition at *
  grind

end Talmud.PlowingShare
