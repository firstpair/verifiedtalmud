import VerifiedTalmud.Catalog

namespace Talmud.ContainedSpecies
open Catalog

/- SOURCE: Jerusalem Talmud Terumot 8:1:12.
MODELING: For Yohanan’s inference compare location alone with the positive category of an animal within another. Excluded denotes the contrasted creeping creature. -/

def scope (p : Person) (inside : Prop) (animal : Prop) := p=«rabbi-yochanan-b-napacha» ∧ inside ∧ animal

theorem excludedCase (inside : Prop) (animal : Prop) (excluded : Prop) : (excluded → ¬animal) → excluded → ¬scope «rabbi-yochanan-b-napacha» inside animal := by
  unfold scope at *
  grind

theorem excessScope (inside : Prop) (animal : Prop) (excluded : Prop) : (excluded ↔ ¬animal) → (inside ∧ ¬scope «rabbi-yochanan-b-napacha» inside animal ↔ inside ∧ excluded) := by
  unfold scope at *
  grind

end Talmud.ContainedSpecies
