import VerifiedTalmud.Catalog

namespace Talmud.WineKinds
open Catalog

/- SOURCE: Avodah Zarah 74a:9–10.
MODELING: Test applying the sale rule that excludes the forbidden value. Distinguish barrels among barrels from blended liquids. -/

def wineKinds (p : Person) (barrels : Prop) (liquid : Prop) :=
 (p=rav ∧ (barrels)) ∨ (p=«shmuel-(amora)» ∧ (barrels ∨ liquid))

theorem contrast (barrels : Prop) (liquid : Prop) : wineKinds «shmuel-(amora)» barrels liquid ∧ ¬wineKinds rav barrels liquid ↔ liquid ∧ ¬barrels := by
  have ne : rav ≠ «shmuel-(amora)» := by decide
  unfold wineKinds; grind

theorem intersection (barrels : Prop) (liquid : Prop) : wineKinds rav barrels liquid ∧ wineKinds «shmuel-(amora)» barrels liquid ↔ barrels := by
  have ne : rav ≠ «shmuel-(amora)» := by decide
  unfold wineKinds; grind

end Talmud.WineKinds
