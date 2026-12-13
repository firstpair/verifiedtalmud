import VerifiedTalmud.Catalog

namespace Talmud.PhasedTribute
open Catalog
set_option autoImplicit false

def cost (p : Person) (n k : Nat) := p=«shmuel-(amora)» ∧ n≤3 ∧ k=40000*n

theorem identify (n m k : Nat) (h : cost «shmuel-(amora)» n k) (j : cost «shmuel-(amora)» m k) : n=m ∧ k≤120000 := by
  unfold cost at *
  grind

theorem last (n k : Nat) (h : cost «shmuel-(amora)» n k) : (¬∃ v, cost «shmuel-(amora)» (n+1) v) ↔ k=120000 := by
  constructor
  · intro x
    unfold cost at *
    apply Classical.byContradiction
    intro h₁
    exact x ⟨40000*(n+1),rfl,by omega,rfl⟩
  · rintro y ⟨v,_,x,_⟩
    unfold cost at h
    omega

end Talmud.PhasedTribute
