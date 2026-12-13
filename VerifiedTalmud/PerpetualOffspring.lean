import VerifiedTalmud.Catalog

namespace Talmud.PerpetualOffspring
open Catalog
set_option autoImplicit false

def descendants (f : Nat → Prop) := (∀ n, 0<n → f n)

theorem beyond (f : Nat → Prop) (n : Nat) (x : descendants f) : f (n+1) ∧ f (n+2) := by
  exact ⟨x _ (by omega),x _ (by omega)⟩

theorem finite (n : Nat) (x : 2≤n) : (1≤n ∧ 2≤n) ∧ ¬descendants (fun i => i≤n) := by
  refine ⟨⟨by omega,x⟩,?_⟩
  intro h
  have := h (n+1) (by omega)
  omega

end Talmud.PerpetualOffspring
