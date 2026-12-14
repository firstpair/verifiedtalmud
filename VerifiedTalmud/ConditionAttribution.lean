import VerifiedTalmud.Catalog

namespace Talmud.ConditionAttribution
open Catalog

/- SOURCE: Gittin 84b:1–3.
MODELING: Restrict to the first prohibited food example. The objection assumes the fulfillment test binds Abaye’s account as well. His answer denies that generality. -/

def ab (p : Person) (valid : Prop) := p=abaye ∧ valid

def baraita (performed : Prop) (valid : Prop) := valid ↔ performed

def applies (performed : Prop) (valid : Prop) (universal : Prop) := universal → (valid ↔ performed)

theorem separatingCase (performed : Prop) (valid : Prop) : ab abaye valid → (¬baraita performed valid ↔ ¬performed) := by
  unfold ab baraita at *
  grind

theorem forceOfAttribution (performed : Prop) (valid : Prop) (universal : Prop) : ab abaye valid → ¬performed → (applies performed valid universal ↔ ¬universal) := by
  unfold ab applies at *
  grind

end Talmud.ConditionAttribution
