import VerifiedTalmud.Catalog

namespace Talmud.HostsErasure
open Catalog

/- SOURCE: Shevuot 35b:5.
MODELING: Only complete erasure of Tzevaot. Shmuel rejects adopting Yose’s permission. Independent obstacles to erasure held separate. -/

def personal (p : Person) (otherBar : Prop) := p=«rabbi-yose-b-chalafta» ∧ ¬otherBar

def usable (p : Person) (otherBar : Prop) (adopted : Prop) := p=«shmuel-(amora)» ∧ adopted ∧ ¬otherBar

theorem practicalDifference (otherBar : Prop) (adopted : Prop) : personal «rabbi-yose-b-chalafta» otherBar ∧ ¬usable «shmuel-(amora)» otherBar adopted ↔ ¬otherBar ∧ ¬adopted := by
  unfold personal usable at *
  grind

theorem noNewPermission (otherBar : Prop) (adopted : Prop) : usable «shmuel-(amora)» otherBar adopted → personal «rabbi-yose-b-chalafta» otherBar := by
  unfold personal usable at *
  grind

end Talmud.HostsErasure
