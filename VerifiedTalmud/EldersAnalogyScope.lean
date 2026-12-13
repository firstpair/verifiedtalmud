import VerifiedTalmud.Catalog

namespace Talmud.EldersAnalogyScope
open Catalog

/- SOURCE: Sotah 44b:18–19.
MODELING: Limit the elders analogy to rank or extend it to the required number, as in the objection. Count means the number is satisfied. -/

def limited (p : Person) (senior : Prop) := p=«rabbi-yehudah-b-ilai» ∧ senior

def full (senior : Prop) (count : Prop) := senior ∧ count

theorem whenTheConjunctionDoesWork (senior : Prop) (count : Prop) : limited «rabbi-yehudah-b-ilai» senior ∧ ¬full senior count ↔ senior ∧ ¬count := by
  unfold limited full at *
  grind

theorem independentCount (senior : Prop) (count : Prop) : limited «rabbi-yehudah-b-ilai» senior → ∀ q : Prop, ((limited «rabbi-yehudah-b-ilai» senior ∧ q ↔ full senior count) ↔ (q ↔ count)) := by
  unfold limited full at *
  grind

end Talmud.EldersAnalogyScope
