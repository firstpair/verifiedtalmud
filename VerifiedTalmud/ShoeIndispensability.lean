import VerifiedTalmud.Catalog

namespace Talmud.ShoeIndispensability
open Catalog
set_option autoImplicit false

def valid (p : Person) (g s : Prop) := p=«rabbi-eliezer-b-hyrcanus» ∧ g ∧ s ∨ p=«rabbi-akiva» ∧ g

theorem difference (g s : Prop) : (valid «rabbi-akiva» g s ∧ ¬valid «rabbi-eliezer-b-hyrcanus» g s) ↔ g ∧ ¬s := by
  have distinct : «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-akiva» := by decide
  unfold valid at *
  grind

theorem common (g s : Prop) : (¬valid «rabbi-akiva» g s ∧ ¬valid «rabbi-eliezer-b-hyrcanus» g s) ↔ ¬g := by
  have distinct : «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-akiva» := by decide
  unfold valid at *
  grind

end Talmud.ShoeIndispensability
