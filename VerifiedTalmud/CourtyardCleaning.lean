import VerifiedTalmud.Catalog

namespace Talmud.CourtyardCleaning
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 4:8:4.
MODELING: Abba distinguishes courtyard size but extends removal to a cowshed of either size. Compare only these two spaces and reserve alley cases. -/

def remove (p : Person) (shed : Prop) (small : Prop) := p=«rabbi-abba» ∧ (shed ∨ small)

theorem criterion (shed : Prop) (small : Prop) : remove «rabbi-abba» shed small ∧ ¬remove «rabbi-abba» shed False ↔ small ∧ ¬shed := by
  unfold remove at *
  grind

theorem consequence (shed : Prop) (small : Prop) (h : ¬small) : remove «rabbi-abba» shed small ↔ shed := by
  unfold remove at *
  grind

end Talmud.CourtyardCleaning
