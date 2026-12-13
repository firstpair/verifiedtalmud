import VerifiedTalmud.Catalog

namespace Talmud.ProtectionOrder
open Catalog

/- SOURCE: Niddah 5b:13–15.
MODELING: Rava’s a fortiori step compares protection in two settings. A sealed vessel that enjoys greater protection in the first loses it in the second. Test the additional premise that lesser protection cannot outperform it. -/

def counter (p : Person) (vessel : Prop) (bedding : Prop) (order : Prop) := p=rava ∧ (¬vessel ∧ bedding ∧ (order → (bedding → vessel)))

theorem criterion (vessel : Prop) (bedding : Prop) (order : Prop) (h : ¬vessel ∧ bedding) : counter rava vessel bedding order ↔ ¬order := by
  unfold counter at *
  grind

theorem consequence (vessel : Prop) (bedding : Prop) (order : Prop) (h : order) : ¬counter rava vessel bedding order := by
  unfold counter at *
  grind

end Talmud.ProtectionOrder
