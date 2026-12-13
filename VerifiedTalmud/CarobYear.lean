import VerifiedTalmud.Catalog

namespace Talmud.CarobYear
open Catalog
set_option autoImplicit false

def counter (p : Person) (b c n : Nat) := p=«rabbi-yonah» ∧ (b<n ∧ n<c)

theorem separation (b c n : Nat) (x : counter «rabbi-yonah» b c n) : b+2≤c ∧ ¬(c<n) := by
  unfold counter at *
  grind

theorem possible (b c : Nat) : (∃ n, counter «rabbi-yonah» b c n) ↔ b+2≤c := by
  constructor
  · rintro ⟨n,h⟩
    unfold counter at h
    grind
  · intro h
    exact ⟨b+1,by unfold counter <;> grind⟩

end Talmud.CarobYear
