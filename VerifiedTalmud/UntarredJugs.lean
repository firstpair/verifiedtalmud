import VerifiedTalmud.Catalog

namespace Talmud.UntarredJugs
open Catalog

/- SOURCE: Jerusalem Talmud Avodah Zarah 2:4:8.
MODELING: Untarred vessels in the local dispute. A separate obstacle may mask the difference between Ammi and Assi. No conclusions on tarred vessels. -/

def allow (p : Person) (untarred : Prop) (otherBar : Prop) := p=«rabbi-ammi» ∧ untarred ∧ ¬otherBar

def rivalBar (p : Person) (untarred : Prop) := p=«rabbi-assi» ∧ untarred

theorem visibleDispute (untarred : Prop) (otherBar : Prop) : untarred → (allow «rabbi-ammi» untarred otherBar ∧ rivalBar «rabbi-assi» untarred ↔ ¬otherBar) := by
  unfold allow rivalBar at *
  grind

theorem maskedDifference (untarred : Prop) (otherBar : Prop) : rivalBar «rabbi-assi» untarred → ¬allow «rabbi-ammi» untarred otherBar → otherBar ∧ allow «rabbi-ammi» untarred False := by
  unfold allow rivalBar at *
  grind

end Talmud.UntarredJugs
