import VerifiedTalmud.Catalog

namespace Talmud.CourtObservers
open Catalog
set_option autoImplicit false

def court (p : Person) (n r : Nat) := p=«rav-zera» ∧ (2≤n ∧ (r=n-2 ∨ r=0))

theorem difference (n r : Nat) (h : court «rav-zera» n r) (a : 0<r) : r+2=n ∧ 2<n := by
  unfold court at *
  grind

theorem quorum (n q : Nat) (h : 0<q) : (∃ r : Nat, court «rav-zera» n r ∧ q≤r) ↔ q+2≤n := by
  constructor
  · rintro ⟨r,x,y⟩
    unfold court at x
    grind
  · intro k
    exact ⟨n-2,by unfold court <;> grind⟩

end Talmud.CourtObservers
