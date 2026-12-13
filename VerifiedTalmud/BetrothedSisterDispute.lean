import VerifiedTalmud.Catalog

namespace Talmud.BetrothedSisterDispute
open Catalog

/- SOURCE: Yevamot 60a:11–12.
MODELING: Restrict to separate examples of a betrothed sister, an otherwise eligible grown sister, or one of the common exclusions. Do not combine conflicting descriptions in applying the baraita. -/

def first (p : Person) (engaged : Prop) (mature : Prop) (otherBar : Prop) := p=«rabbi-meir» ∧ ¬otherBar ∧ (engaged ∨ mature)

def second (p : Person) (mature : Prop) (otherBar : Prop) := p=«shimon-bar-yochai» ∧ ¬otherBar ∧ mature

theorem exactDispute (engaged : Prop) (mature : Prop) (otherBar : Prop) : ¬(first «rabbi-meir» engaged mature otherBar ↔ second «shimon-bar-yochai» mature otherBar) ↔ engaged ∧ ¬mature ∧ ¬otherBar := by
  unfold first second at *
  grind

theorem agreedPositiveCase (engaged : Prop) (mature : Prop) (otherBar : Prop) : first «rabbi-meir» engaged mature otherBar ∧ second «shimon-bar-yochai» mature otherBar ↔ mature ∧ ¬otherBar := by
  unfold first second at *
  grind

end Talmud.BetrothedSisterDispute
