import VerifiedTalmud.Catalog

namespace Talmud.ScribesInterruption
open Catalog

/- SOURCE: Jerusalem Talmud Bikkurim 3:3:12.
MODELING: Compare permissions for scribes to interrupt, as cited to explain the conduct reported by Rabbi Zeira. Restrict the additional category to the named mitzvah domain. -/

def ordinary (shema : Prop) := shema

def broad (shema : Prop) (prayer : Prop) (other : Prop) := shema ∨ prayer ∨ other

theorem distinctObligations (shema : Prop) (prayer : Prop) (other : Prop) : ¬(ordinary shema ↔ broad shema prayer other) ↔ ¬shema ∧ (prayer ∨ other) := by
  unfold ordinary broad at *
  grind

theorem prayerContrast (shema : Prop) (prayer : Prop) (other : Prop) : ¬other → broad shema prayer other → ¬ordinary shema → prayer := by
  unfold ordinary broad at *
  grind

end Talmud.ScribesInterruption
