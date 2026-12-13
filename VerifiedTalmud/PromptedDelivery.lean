import VerifiedTalmud.Catalog

namespace Talmud.PromptedDelivery
open Catalog

/- SOURCE: Jerusalem Talmud Gittin 6:1:8.
MODELING: Restrict to the paired ambiguous handovers. Under Rabbi the preceding request changes the outcome. Take the sages’ statement only as requiring the woman’s express assent. -/

def contrast (p : Person) (prompted : Prop) (valid : Prop) := p=rabi ∧ (valid ↔ prompted)

def condition (assent : Prop) (valid : Prop) := valid → assent

theorem residualConflict (prompted : Prop) (assent : Prop) (valid : Prop) : contrast rabi prompted valid ∧ ¬condition assent valid ↔ valid ∧ prompted ∧ ¬assent := by
  unfold contrast condition at *
  grind

theorem jointLimit (prompted : Prop) (assent : Prop) (valid : Prop) : ¬assent → (contrast rabi prompted valid ∧ condition assent valid ↔ ¬prompted ∧ ¬valid) := by
  unfold contrast condition at *
  grind

end Talmud.PromptedDelivery
