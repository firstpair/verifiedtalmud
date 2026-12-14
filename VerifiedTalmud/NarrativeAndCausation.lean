import VerifiedTalmud.Catalog

namespace Talmud.NarrativeAndCausation
open Catalog

/- SOURCE: Yoma 84a:6.
MODELING: Use only Abaye's temporal report. Test the stronger claim of causation through the necessary condition that a cause so credited was followed by recovery. No medical recommendation. -/

def report (p : Person) (earlierSuccess : Prop) (laterSuccess : Prop) := p=abaye ∧ ¬earlierSuccess ∧ laterSuccess

def necessary (laterSuccess : Prop) (causal : Prop) := causal → laterSuccess

theorem noInferenceFromSequence (earlierSuccess : Prop) (laterSuccess : Prop) : report abaye earlierSuccess laterSuccess → necessary laterSuccess True ∧ necessary laterSuccess False := by
  unfold report necessary at *
  grind

theorem universalSuccessExcluded (earlierSuccess : Prop) (laterSuccess : Prop) : report abaye earlierSuccess laterSuccess → ¬(laterSuccess → earlierSuccess) ∧ ¬(earlierSuccess ↔ laterSuccess) := by
  unfold report at *
  grind

end Talmud.NarrativeAndCausation
