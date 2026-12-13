import VerifiedTalmud.Catalog

namespace Talmud.FigRipeness
open Catalog

/- SOURCE: Jerusalem Talmud Sheviit 4:6:5.
MODELING: Apply Reish Lakish’s restriction of the early disagreement to unripe figs and set aside the distinct Sabbatical-year qualification. Treat the quoted dispute at the stage before tithe maturity. -/

def susceptible (p : Person) fig (mature : Prop) :=
 (p=Person.akiva ∧ (fig ∨ mature)) ∨ (p=«rabbi-yohanan-b-nuri» ∧ (mature))

theorem contrast fig (mature : Prop) : susceptible Person.akiva fig mature ∧ ¬susceptible «rabbi-yohanan-b-nuri» fig mature ↔ fig ∧ ¬mature := by
  have ne : Person.akiva ≠ «rabbi-yohanan-b-nuri» := by decide
  unfold susceptible; grind

theorem intersection fig (mature : Prop) : ¬susceptible Person.akiva fig mature ∧ ¬susceptible «rabbi-yohanan-b-nuri» fig mature ↔ ¬fig ∧ ¬mature := by
  have ne : Person.akiva ≠ «rabbi-yohanan-b-nuri» := by decide
  unfold susceptible; grind

end Talmud.FigRipeness
