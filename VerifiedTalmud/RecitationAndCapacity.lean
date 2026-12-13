import VerifiedTalmud.Catalog

namespace Talmud.RecitationAndCapacity
open Catalog

/- SOURCE: Yevamot 104b:3–5.
MODELING: Model Rava’s distinction between inability to recite and the legal-capacity objection in this exchange only. Assume the remaining acts sufficient. -/

def answer (p : Person) (capacity : Prop) (valid : Prop) := p=rava ∧ (valid ↔ capacity)

def challenge (speaks : Prop) (valid : Prop) := valid → speaks

theorem counterexample (speaks : Prop) (capacity : Prop) (valid : Prop) : answer rava capacity valid → (¬challenge speaks valid ↔ capacity ∧ ¬speaks) := by
  unfold answer challenge at *
  grind

theorem failedDiagnostic (speaks : Prop) (valid : Prop) : ¬speaks → valid → answer rava True valid ∧ ¬answer rava False valid := by
  unfold answer at *
  grind

end Talmud.RecitationAndCapacity
