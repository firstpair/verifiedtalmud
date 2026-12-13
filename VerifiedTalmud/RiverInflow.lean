import VerifiedTalmud.Catalog

namespace Talmud.RiverInflow
open Catalog

/- SOURCE: Avodah Zarah 39a:4–6.
MODELING: Model the explanation for Abaye's earlier permission by absence of local reproduction. Test that rationale against the later inflow objection. Salinity is treated as insufficient in light of the stated observation. -/

def localTest (p : Person) (reproduces : Prop) := p=abaye ∧ ¬reproduces

def excluded (reproduces : Prop) (imported : Prop) := ¬(reproduces ∨ imported)

theorem inflowLoophole (reproduces : Prop) (imported : Prop) : localTest abaye reproduces ∧ ¬excluded reproduces imported ↔ ¬reproduces ∧ imported := by
  unfold localTest excluded at *
  grind

theorem noSubstitute (reproduces : Prop) (imported : Prop) (saline : Prop) : saline → localTest abaye reproduces → (excluded reproduces imported ↔ ¬imported) := by
  unfold localTest excluded at *
  grind

end Talmud.RiverInflow
