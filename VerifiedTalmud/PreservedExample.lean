import VerifiedTalmud.Catalog

namespace Talmud.PreservedExample
open Catalog
set_option autoImplicit false

def compatible (p : Person) (o e : Nat) := p=«rabbi-yehoshua-b-levi» ∧ (o≤e ∧ e<12)

theorem window (o : Nat) : (∃ e, compatible «rabbi-yehoshua-b-levi» o e) ↔ o<12 := by
  constructor
  · rintro ⟨e,h⟩
    unfold compatible at h
    grind
  · intro h
    exact ⟨o,by unfold compatible <;> grind⟩

theorem parallel (a b : Nat) : (∃ e, compatible «rabbi-yehoshua-b-levi» a e ∧ compatible «rabbi-yehoshua-b-levi» b e) ↔ a<12 ∧ b<12 := by
  constructor
  · rintro ⟨e,x,y⟩
    unfold compatible at x y
    grind
  · rintro ⟨x,y⟩
    exact ⟨max a b,by unfold compatible <;> grind⟩

end Talmud.PreservedExample
