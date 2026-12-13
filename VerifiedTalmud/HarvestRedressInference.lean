import VerifiedTalmud.Catalog

namespace Talmud.HarvestRedressInference
open Catalog

/- SOURCE: Chagigah 17b:9–11.
MODELING: Model the two proposed contexts for the permission to reap and the exclusion of festival-day labor. Distinguish extending the opportunity for redress from importing all labor restrictions. -/

def scope (festival : Prop) (redress : Prop) := festival ∨ redress

def labor (festival : Prop) (reaping : Prop) := festival → ¬reaping

def imported (redress : Prop) (reaping : Prop) := redress → ¬reaping

theorem contextForced (festival : Prop) (redress : Prop) (reaping : Prop) : scope festival redress → labor festival reaping → reaping → redress ∧ ¬festival := by
  unfold scope labor at *
  grind

theorem whyASecondSource (festival : Prop) (redress : Prop) (reaping : Prop) : labor festival reaping → imported redress reaping → reaping → ¬scope festival redress := by
  unfold scope labor imported at *
  grind

end Talmud.HarvestRedressInference
