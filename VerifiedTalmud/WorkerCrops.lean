import VerifiedTalmud.Catalog

namespace Talmud.WorkerCrops
open Catalog

/- SOURCE: Jerusalem Talmud Bava Metzia 7:3:1–2.
MODELING: Use the reading of La on figs and grapes, holding other employment conditions fixed. Two crop kinds are encoded as booleans. -/

def allowed (p : Person) (work snack : Bool) := p=«rabbi-ila-jerusalem» ∧ work=snack

theorem both (a b : Bool) : (∃ s, allowed «rabbi-ila-jerusalem» a s ∧ allowed «rabbi-ila-jerusalem» b s) ↔ a=b := by
  simp [allowed] <;> grind

theorem swap (a b : Bool) : allowed «rabbi-ila-jerusalem» (!a) (!b) ↔ allowed «rabbi-ila-jerusalem» a b := by
  simp [allowed]

end Talmud.WorkerCrops
