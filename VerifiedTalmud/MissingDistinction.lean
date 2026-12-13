import VerifiedTalmud.Catalog

namespace Talmud.MissingDistinction
open Catalog

/- SOURCE: Chullin 6a:1.
MODELING: Reconstruct the inference from the missing supervision distinction. Assume that if a resolution was available it would have been offered. No personal identification is imported from the English supplement. -/

def alternative (accepted : Prop) (available : Prop) := ¬accepted → available

def completeness (available : Prop) (answered : Prop) := available → answered

theorem derivingAcceptance (accepted : Prop) (available : Prop) (answered : Prop) : alternative accepted available → completeness available answered → ¬answered → accepted ∧ ¬available := by
  unfold alternative completeness at *
  grind

theorem dependencyOnCompleteness (available : Prop) (answered : Prop) : available → ¬answered → alternative False available ∧ ¬completeness available answered ∧ alternative True available := by
  unfold alternative completeness at *
  grind

end Talmud.MissingDistinction
