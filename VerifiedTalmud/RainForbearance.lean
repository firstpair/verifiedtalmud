import VerifiedTalmud.Catalog

namespace Talmud.RainForbearance
open Catalog
set_option autoImplicit false

def prayer (p : Person) (a f g : Prop) := p=«rabbi-eliezer-b-hyrcanus» ∧ ¬a ∧ ¬f ∨ p=«rabbi-akiva» ∧ a ∧ f ∧ ¬g

theorem contrast (a b c d g : Prop) (h : prayer «rabbi-eliezer-b-hyrcanus» a b g) (k : prayer «rabbi-akiva» c d g) : (a ↔ ¬c) ∧ (b ↔ ¬d) ∧ (c ↔ d) := by
  have distinct : «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-akiva» := by decide
  unfold prayer at *
  grind

theorem ranking (a b c d g : Prop) (h : prayer «rabbi-eliezer-b-hyrcanus» a b g) (k : prayer «rabbi-akiva» c d g) : ¬((c ∧ ¬a) → g) ∧ (c ∧ ¬a → d ∧ ¬b) := by
  have distinct : «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-akiva» := by decide
  unfold prayer at *
  grind

end Talmud.RainForbearance
