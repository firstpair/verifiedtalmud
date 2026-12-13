import VerifiedTalmud.Catalog

namespace Talmud.CompletionAndValidity
open Catalog

/- SOURCE: Chullin 29b:2.
MODELING: Abstract the distinction between preferred completion and absence of invalidation in the response. Restrict to this ground alone. No procedural details are modeled. -/

def minimum (threshold : Prop) (valid : Prop) := threshold → valid

def full (complete : Prop) (valid : Prop) := valid → complete

theorem whereNecessityFails (threshold : Prop) (complete : Prop) (valid : Prop) : minimum threshold valid → threshold → ¬complete → ¬full complete valid := by
  unfold minimum full at *
  grind

theorem hiddenPremise (threshold : Prop) (complete : Prop) (valid : Prop) : minimum threshold valid → full complete valid → (threshold → complete) ∧ (¬complete → ¬threshold) := by
  unfold minimum full at *
  grind

end Talmud.CompletionAndValidity
