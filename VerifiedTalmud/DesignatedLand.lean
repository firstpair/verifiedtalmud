import VerifiedTalmud.Catalog

namespace Talmud.DesignatedLand
open Catalog

/- SOURCE: Jerusalem Talmud Sheviit 10:1:3.
MODELING: Compare Jeremiah’s distinction with the final inference from Rav that depends on explicit designation. A designation requires land. -/

def first (p : Person) (land : Prop) (remitted : Prop) := p=«rabbi-yirmeyah» ∧ (remitted ↔ ¬land)

def lastRule (p : Person) (land : Prop) (assigned : Prop) (remitted : Prop) := p=rav ∧ (land → (remitted ↔ assigned))

theorem necessaryAgreement (land : Prop) (assigned : Prop) (remitted : Prop) : land → (first «rabbi-yirmeyah» land remitted ∧ lastRule rav land assigned remitted ↔ ¬assigned ∧ ¬remitted) := by
  unfold first lastRule at *
  grind

theorem scopeGap (land : Prop) (assigned : Prop) (remitted : Prop) : ¬land → lastRule rav land assigned True ∧ lastRule rav land assigned False ∧ (first «rabbi-yirmeyah» land remitted ↔ remitted) := by
  unfold first lastRule at *
  grind

end Talmud.DesignatedLand
