import VerifiedTalmud.Catalog

namespace Talmud.InheritedTeruma
open Catalog
set_option autoImplicit false

def allocation (p : Person) (a b c : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (0<a ∧ 0<b ∧ c=a+b)

theorem transfer (a b c : Nat) (h : allocation «rabbi-yochanan-b-napacha» a b c) : a<c ∧ c-a=b ∧ c≠a := by
  unfold allocation at *
  grind

theorem constraint (a c : Nat) : (∃ b, allocation «rabbi-yochanan-b-napacha» a b c) ↔ (0<a ∧ a<c) := by
  unfold allocation
  constructor
  · rintro ⟨b,h⟩
    omega
  · intro h
    exact ⟨c-a, rfl, by omega⟩

end Talmud.InheritedTeruma
