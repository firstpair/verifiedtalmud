import VerifiedTalmud.Catalog

namespace Talmud.OutsideContract
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 1:8:3.
MODELING: Ila construes the other-town exception as removing attachment restrictions but preserving the contract requirement. Assume work at the workers’ premises. -/

def outsideContract (p : Person) (contract : Prop) (away : Prop) (detached : Prop) := p=«rabbi-ila-jerusalem» ∧ (contract ∧ (away ∨ detached))

theorem criterion (contract : Prop) (detached : Prop) : outsideContract «rabbi-ila-jerusalem» contract True detached ∧ ¬outsideContract «rabbi-ila-jerusalem» contract False detached ↔ contract ∧ ¬detached := by
  unfold outsideContract at *
  grind

theorem consequence (contract : Prop) (detached : Prop) : ¬outsideContract «rabbi-ila-jerusalem» contract True detached ↔ ¬contract := by
  unfold outsideContract at *
  grind

end Talmud.OutsideContract
