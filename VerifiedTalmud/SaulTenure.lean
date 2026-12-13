import VerifiedTalmud.Catalog

namespace Talmud.SaulTenure
open Catalog
set_option autoImplicit false

def tenure (p : Person) (a b : Nat) := p=«king-saul» ∧ (a≤b)

theorem throughout (a b : Nat) (h : tenure «king-saul» a b) : (∀ t : Nat, t<b → a≤t) ↔ a=0 := by
  unfold tenure at h
  constructor
  · intro k
    by_cases z : b=0
    · omega
    · have := k 0 (by omega)
      omega
  · grind

theorem mixed (a b : Nat) (_h : tenure «king-saul» a b) (x : 0<a) (y : a<b) : ∃ t u : Nat, t<a ∧ a≤u ∧ u<b ∧ t<u := by
  exact ⟨0,a,x,Nat.le_refl a,y,x⟩

end Talmud.SaulTenure
