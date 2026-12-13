import VerifiedTalmud.Catalog

namespace Talmud.FireDistances
open Catalog
set_option autoImplicit false

def within (p : Person) (d : Nat) := p=«rabbi-eliezer-b-hyrcanus» ∧ d≤16 ∨ p=«rabbi-akiva» ∧ d≤50

theorem gap (d : Nat) : (within «rabbi-akiva» d ∧ ¬ within «rabbi-eliezer-b-hyrcanus» d) ↔ 16<d ∧ d≤50 := by
  have distinct : «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-akiva» := by decide
  unfold within at *
  grind

theorem broader (d : Nat) (x : within «rabbi-eliezer-b-hyrcanus» d) : within «rabbi-akiva» (d+34) ∧ (¬ within «rabbi-akiva» (d+35) ↔ d=16) := by
  have distinct : «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-akiva» := by decide
  unfold within at *
  grind

end Talmud.FireDistances
