import VerifiedTalmud.Catalog

namespace Talmud.DustQuantity
open Catalog
set_option autoImplicit false

def enough (p : Person) (q t : Nat) := p=«shmuel-(amora)» ∧ t≤q

theorem pool (a b t : Nat) (h : a<t) : enough «shmuel-(amora)» (a+b) t ↔ t-a≤b := by
  unfold enough at *
  grind

theorem divide (q t : Nat) : enough «shmuel-(amora)» q (t+t) ↔ ∃ a b, a+b=q ∧ enough «shmuel-(amora)» a t ∧ enough «shmuel-(amora)» b t := by
  unfold enough
  constructor
  · intro h
    exact ⟨t,q-t,by grind⟩
  · grind

end Talmud.DustQuantity
