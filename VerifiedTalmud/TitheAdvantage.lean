import VerifiedTalmud.Catalog

namespace Talmud.TitheAdvantage
open Catalog
set_option autoImplicit false

def assessment (p : Person) (t s : Prop) := p=«rabbi-eliezer-b-hyrcanus» ∧ t ∧ s ∨ p=«rabban-gamliel» ∧ ¬t ∧ ¬s

theorem pair (t s : Prop) (x : assessment «rabbi-eliezer-b-hyrcanus» t s ∨ assessment «rabban-gamliel» t s) : (t ↔ s) ∧ (s ↔ assessment «rabbi-eliezer-b-hyrcanus» t s) := by
  have distinct : «rabbi-eliezer-b-hyrcanus» ≠ «rabban-gamliel» := by decide
  unfold assessment at *
  grind

theorem outside (t s : Prop) : (¬assessment «rabbi-eliezer-b-hyrcanus» t s ∧ ¬assessment «rabban-gamliel» t s) ↔ ¬(t ↔ s) := by
  have distinct : «rabbi-eliezer-b-hyrcanus» ≠ «rabban-gamliel» := by decide
  unfold assessment at *
  grind

end Talmud.TitheAdvantage
