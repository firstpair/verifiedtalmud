import VerifiedTalmud.Catalog

namespace Talmud.AllDeeds
open Catalog
set_option autoImplicit false

def potter (p : Person) (m i c : Nat) := p=«rabbi-elazar-b-pedat» ∧ (i<m ∧ m≤c)

theorem ability (m i c : Nat) (x : potter «rabbi-elazar-b-pedat» m i c) : i<c ∧ i+1≤c := by
  unfold potter at *
  grind

theorem asymmetry (m i : Nat) (h : i<m) : (∃ c, i≤c ∧ ¬ potter «rabbi-elazar-b-pedat» m i c ∧ c<m) := by
  exact ⟨i,by unfold potter <;> grind⟩

end Talmud.AllDeeds
