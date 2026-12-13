import VerifiedTalmud.Catalog

namespace Talmud.SecondCandidate
open Catalog
set_option autoImplicit false

def finalAt (p : Person) (event : Option Nat) (t : Nat) :=
  p = «rabbi-elazar-b-pedat» ∧ ∃ n, event = some n ∧ n ≤ t

theorem persists (e : Option Nat) (t d : Nat) (h : finalAt «rabbi-elazar-b-pedat» e t) :
    finalAt «rabbi-elazar-b-pedat» e (t+d) := by
  rcases h with ⟨_,a,g,h⟩
  exact ⟨rfl,a,g,by omega⟩

theorem contrast (t u : Nat) :
    ¬finalAt «rabbi-elazar-b-pedat» (some u) t ↔ t < u := by
  simp [finalAt]

end Talmud.SecondCandidate
