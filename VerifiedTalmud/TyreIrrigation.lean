import VerifiedTalmud.Catalog

namespace Talmud.TyreIrrigation
open Catalog

/- SOURCE: Jerusalem Talmud Sheviit 6:2:6.
MODELING: Model the suggestion about watering for crops and the objection to extending it to ploughing. Leave the latter permission unresolved. -/

def answer (seed : Prop) (irrigation : Prop) := seed → irrigation

def extension (seed : Prop) (irrigation : Prop) (ploughing : Prop) := seed ∧ irrigation → ploughing

theorem costOfExtension (seed : Prop) (irrigation : Prop) (ploughing : Prop) : seed → ¬ploughing → ¬(answer seed irrigation ∧ extension seed irrigation ploughing) := by
  unfold answer extension at *
  grind

theorem restrictedAnswer (seed : Prop) (irrigation : Prop) (ploughing : Prop) : answer seed irrigation ∧ ¬extension seed irrigation ploughing ↔ seed ∧ irrigation ∧ ¬ploughing := by
  unfold answer extension at *
  grind

end Talmud.TyreIrrigation
