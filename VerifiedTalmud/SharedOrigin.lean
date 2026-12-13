import VerifiedTalmud.Catalog

namespace Talmud.SharedOrigin
open Catalog
set_option autoImplicit false

def months (p : Person) (o a b : Nat) := p=«abaye» ∧ (a=o+6 ∧ b=o+9)

theorem separation (o a b : Nat) (x : months «abaye» o a b) : b-a=3 ∧ a-o=6 := by
  unfold months at *
  grind

theorem inverse (a b : Nat) : (∃ o : Nat, months «abaye» o a b) ↔ 6≤a ∧ b=a+3 := by
  unfold months
  constructor
  · rintro ⟨o,h⟩
    omega
  · intro h
    exact ⟨a-6,rfl,by omega⟩

end Talmud.SharedOrigin
