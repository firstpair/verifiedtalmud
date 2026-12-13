import VerifiedTalmud.Catalog

namespace Talmud.SaltReading
open Catalog

/- SOURCE: Menachot 20a:2–3.
MODELING: Abaye’s proposed reading of no salting by a priest permits performance by another. Yosef objects to the latter’s access. Test the linguistic contrast alone. -/

def saltReading (p : Person) (priest : Prop) (other : Prop) := p=abaye ∧ (¬priest ∧ (priest ∨ other))

theorem criterion (priest : Prop) (other : Prop) : saltReading abaye priest other ↔ ¬priest ∧ other := by
  unfold saltReading at *
  grind

theorem consequence (priest : Prop) (other : Prop) (h : ¬other) : ¬saltReading abaye priest other ∧ (¬priest ↔ ¬(priest ∨ other)) := by
  unfold saltReading at *
  grind

end Talmud.SaltReading
