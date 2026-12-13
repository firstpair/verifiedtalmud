import VerifiedTalmud.Catalog

namespace Talmud.UnownedProduce
open Catalog

/- SOURCE: Jerusalem Talmud Kilayim 7:3:5.
MODELING: Apply Akiva’s ownership restriction independently to possible sanctification of each crop. No sufficiency of ownership implied. -/

def limit (p : Person) (vineOwned : Prop) (grainOwned : Prop) (vineAffected : Prop) (grainAffected : Prop) := p=Person.akiva ∧ (vineAffected → vineOwned) ∧ (grainAffected → grainOwned)

theorem neighborPair (vineOwned : Prop) (grainOwned : Prop) (vineAffected : Prop) (grainAffected : Prop) : limit Person.akiva vineOwned grainOwned vineAffected grainAffected → ¬vineOwned → ¬grainOwned → ¬vineAffected ∧ ¬grainAffected := by
  unfold limit at *
  grind

theorem singleOwnership (vineOwned : Prop) (grainOwned : Prop) (vineAffected : Prop) (grainAffected : Prop) : limit Person.akiva vineOwned grainOwned vineAffected grainAffected → ¬vineOwned → grainOwned → vineAffected ∨ grainAffected → grainAffected ∧ ¬vineAffected := by
  unfold limit at *
  grind

end Talmud.UnownedProduce
