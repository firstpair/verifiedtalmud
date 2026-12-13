import VerifiedTalmud.Catalog

namespace Talmud.CourtyardPractice
open Catalog

/- SOURCE: Eruvin 12a:20.
MODELING: Samuel’s instruction about issuing a practical ruling. Use a strict majority and boards counted at the relevant sides. -/

def threshold (p : Person) (standing : Nat) (gap : Nat) (boards : Nat) := p=«shmuel-(amora)» ∧ (standing>gap ∨ boards≥2)

theorem tiedWall (standing : Nat) (gap : Nat) (boards : Nat) : standing=gap → (threshold «shmuel-(amora)» standing gap boards ↔ boards≥2) := by
  unfold threshold at *
  grind

theorem lossOfMargin (standing : Nat) (gap : Nat) (boards : Nat) : boards<2 → (threshold «shmuel-(amora)» standing gap boards ∧ ¬threshold «shmuel-(amora)» standing (gap+1) boards ↔ standing=gap+1) := by
  unfold threshold at *
  grind

end Talmud.CourtyardPractice
