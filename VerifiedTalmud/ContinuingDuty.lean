import VerifiedTalmud.Catalog

namespace Talmud.ContinuingDuty
open Catalog

/- SOURCE: Jerusalem Talmud Sotah 9:6:7.
MODELING: Mattaniah contrasts expiation and continuing obligation. Complete means no further obligation on this issue. -/

def reading (p : Person) (purged : Prop) (obligation : Prop) := p=«rebbi-mattaniah» ∧ purged ∧ obligation

def criterion (obligation : Prop) (complete : Prop) := complete ↔ ¬obligation

theorem nonfinality (purged : Prop) (obligation : Prop) (complete : Prop) : reading «rebbi-mattaniah» purged obligation → criterion obligation complete → ¬(purged → complete) := by
  unfold reading criterion at *
  grind

theorem distinctStatuses (purged : Prop) (obligation : Prop) (complete : Prop) : reading «rebbi-mattaniah» purged obligation → (purged ↔ complete) → ¬criterion obligation complete := by
  unfold reading criterion at *
  grind

end Talmud.ContinuingDuty
