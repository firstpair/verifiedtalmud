import VerifiedTalmud.Catalog

namespace Talmud.LossInference
open Catalog

/- SOURCE: Jerusalem Talmud Shevuot 8:1:6.
MODELING: Ishmael infers compensation for loss by comparison to theft. Nearer states the assumed order of proximity to duress. Akiva’s reading supplies loss directly. -/

def analogy (p : Person) (theft : Prop) (loss : Prop) (nearer : Prop) := p=«rabbi-yishmael-b-elisha» ∧ (theft ∧ nearer → loss)

def inclusion (p : Person) (loss : Prop) := p=Person.akiva ∧ loss

theorem convergence (theft : Prop) (loss : Prop) (nearer : Prop) : theft → nearer → (analogy «rabbi-yishmael-b-elisha» theft loss nearer ↔ inclusion Person.akiva loss) := by
  unfold analogy inclusion at *
  grind

theorem analogyLimits (theft : Prop) (loss : Prop) (nearer : Prop) : analogy «rabbi-yishmael-b-elisha» theft loss nearer ∧ ¬inclusion Person.akiva loss ↔ ¬loss ∧ (¬theft ∨ ¬nearer) := by
  unfold analogy inclusion at *
  grind

end Talmud.LossInference
