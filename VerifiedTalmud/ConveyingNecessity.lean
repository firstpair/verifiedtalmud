import VerifiedTalmud.Catalog

namespace Talmud.ConveyingNecessity
open Catalog
set_option autoImplicit false

def disqualifies (p : Person) (g l : Prop) := p=«shimon-bar-yochai» ∧ g ∨ p=«rabbi-eliezer-b-hyrcanus» ∧ l

theorem difference (g l : Prop) (h : g → l) : ¬(disqualifies «shimon-bar-yochai» g l ↔ disqualifies «rabbi-eliezer-b-hyrcanus» g l) ↔ l ∧ ¬g := by
  have distinct : «shimon-bar-yochai» ≠ «rabbi-eliezer-b-hyrcanus» := by decide
  unfold disqualifies at *
  grind

theorem contrast (u v : Prop) (h : u ↔ ¬v) : ¬(disqualifies «rabbi-eliezer-b-hyrcanus» False u ↔ disqualifies «rabbi-eliezer-b-hyrcanus» False v) ∧ (disqualifies «shimon-bar-yochai» False u ↔ disqualifies «shimon-bar-yochai» False v) := by
  have distinct : «shimon-bar-yochai» ≠ «rabbi-eliezer-b-hyrcanus» := by decide
  unfold disqualifies at *
  grind

end Talmud.ConveyingNecessity
