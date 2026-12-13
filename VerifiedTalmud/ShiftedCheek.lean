import VerifiedTalmud.Catalog

namespace Talmud.ShiftedCheek
open Catalog
set_option autoImplicit false

def measure (p : Person) (s c d : Nat) := (p=«shmuel-(amora)» ∧ c≤d) ∨ (p=«rabbi-eliezer-b-hyrcanus» ∧ s≤d)

theorem distinction (s c d : Nat) : (measure «rabbi-eliezer-b-hyrcanus» s c d ∧ ¬ measure «shmuel-(amora)» s c d) ↔ s≤d ∧ d<c := by
  have distinct : «shmuel-(amora)» ≠ «rabbi-eliezer-b-hyrcanus» := by decide
  unfold measure at *
  grind

theorem noDistinction (s c : Nat) (h : s≤c) : (measure «shmuel-(amora)» s c s ↔ measure «rabbi-eliezer-b-hyrcanus» s c s) ↔ s=c := by
  have distinct : «shmuel-(amora)» ≠ «rabbi-eliezer-b-hyrcanus» := by decide
  unfold measure at *
  grind

end Talmud.ShiftedCheek
