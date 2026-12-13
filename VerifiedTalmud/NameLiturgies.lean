import VerifiedTalmud.Catalog

namespace Talmud.NameLiturgies
open Catalog
set_option autoImplicit false

def hearing (p : Person) (a b n : Nat) := p=«rabbi-tarfon» ∧ (1≤a ∧ a+b=n ∧ n=6+3+1)

theorem limit (a b n : Nat) (h : hearing «rabbi-tarfon» a b n) : b≤9 ∧ (b=9 ↔ a=1) := by
  unfold hearing at *
  grind

theorem openCount (k : Nat) : (∃ a n : Nat, hearing «rabbi-tarfon» a k n) ↔ k<10 := by
  constructor
  · rintro ⟨a,n,h⟩
    unfold hearing at h
    grind
  · intro h
    exact ⟨10-k,10,by unfold hearing <;> grind⟩

end Talmud.NameLiturgies
