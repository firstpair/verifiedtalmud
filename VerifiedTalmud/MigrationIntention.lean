import VerifiedTalmud.Catalog

namespace Talmud.MigrationIntention
open Catalog
set_option autoImplicit false

def counts (p : Person) (i u : Prop) := p=«rava» ∧ (i ∧ u)

theorem silent (i j : Prop) : (counts «rava» i False ↔ counts «rava» j False) ∧ ¬ counts «rava» i False := by
  unfold counts at *
  grind

theorem time (i u v : Prop) : (counts «rava» i v ∧ ¬ counts «rava» i u) ↔ i ∧ v ∧ ¬u := by
  unfold counts at *
  grind

end Talmud.MigrationIntention
