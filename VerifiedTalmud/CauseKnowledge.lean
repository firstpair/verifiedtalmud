import VerifiedTalmud.Catalog

namespace Talmud.CauseKnowledge
open Catalog
set_option autoImplicit false

def sufficient (p : Person) (i k : Prop) := p=«rabbi-eliezer-b-hyrcanus» ∧ i ∧ k ∨ p=«rabbi-akiva» ∧ i

theorem gap (i k : Prop) : (sufficient «rabbi-akiva» i k ∧ ¬sufficient «rabbi-eliezer-b-hyrcanus» i k) ↔ i ∧ ¬k := by
  have distinct : «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-akiva» := by decide
  unfold sufficient at *
  grind

theorem resolution (i k : Prop) : (sufficient «rabbi-eliezer-b-hyrcanus» i True ∧ ¬sufficient «rabbi-eliezer-b-hyrcanus» i k) ↔ (sufficient «rabbi-akiva» i k ∧ ¬sufficient «rabbi-eliezer-b-hyrcanus» i k) := by
  have distinct : «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-akiva» := by decide
  unfold sufficient at *
  grind

end Talmud.CauseKnowledge
