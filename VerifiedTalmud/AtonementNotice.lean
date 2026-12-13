import VerifiedTalmud.Catalog

namespace Talmud.AtonementNotice
open Catalog
set_option autoImplicit false

def gift (p : Person) (notice atone : Nat) := p = «rava» ∧ atone < notice
def lost (p : Person) (notice atone : Nat) := p = «rava» ∧ notice < atone

theorem change (a b t : Nat) : (lost «rava» a t ∧ gift «rava» b t) ↔ a < t ∧ t < b := by
  unfold gift lost at *
  grind

theorem intermediate (a b : Nat) : (∃ t, lost «rava» a t ∧ gift «rava» b t) ↔ a+2 ≤ b := by
  simp only [change]
  constructor
  · rintro ⟨t,x,y⟩
    omega
  · intro h
    exact ⟨a+1,by omega,by omega⟩

end Talmud.AtonementNotice
