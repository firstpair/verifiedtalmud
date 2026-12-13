import VerifiedTalmud.Catalog

namespace Talmud.ModiinBoundary
open Catalog
set_option autoImplicit false

def far (p : Person) (t m d : Nat) := (p=«rabbi-akiva» ∧ m≤d) ∨ (p=«rabbi-eliezer-b-hyrcanus» ∧ t≤d)

theorem gap (t m d : Nat) : (far «rabbi-eliezer-b-hyrcanus» t m d ∧ ¬ far «rabbi-akiva» t m d) ↔ t≤d ∧ d<m := by
  have distinct : «rabbi-akiva» ≠ «rabbi-eliezer-b-hyrcanus» := by decide
  unfold far at *
  grind

theorem common (t m d : Nat) (h : t≤m) : (far «rabbi-eliezer-b-hyrcanus» t m d ∧ far «rabbi-akiva» t m d ↔ m≤d) ∧ (¬far «rabbi-eliezer-b-hyrcanus» t m d → ¬far «rabbi-akiva» t m d) := by
  have distinct : «rabbi-akiva» ≠ «rabbi-eliezer-b-hyrcanus» := by decide
  unfold far at *
  grind

end Talmud.ModiinBoundary
