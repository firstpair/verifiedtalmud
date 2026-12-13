import VerifiedTalmud.Catalog

namespace Talmud.FoldedLamp
open Catalog
set_option autoImplicit false

def report (p : Person) (i l : Prop) := p=«rabbi-eliezer-b-hyrcanus» ∧ i ∧ ¬l ∨ p=«rabbi-akiva» ∧ ¬i ∧ l

theorem inverse (p : Person) (i l : Prop) (h : report p i l) : (i ↔ ¬l) ∧ (p=«rabbi-eliezer-b-hyrcanus» ↔ i) := by
  have distinct : «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-akiva» := by decide
  unfold report at *
  grind

theorem exchange (i l : Prop) : report «rabbi-eliezer-b-hyrcanus» i l ↔ report «rabbi-akiva» l i := by
  have distinct : «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-akiva» := by decide
  unfold report at *
  grind

end Talmud.FoldedLamp
