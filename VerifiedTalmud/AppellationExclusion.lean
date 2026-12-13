import VerifiedTalmud.Catalog

namespace Talmud.AppellationExclusion
open Catalog

/- SOURCE: Sanhedrin 60a:19.
MODELING: Samuel’s necessary condition for ritual tearing. Assume a reference only by appellation excludes the specific name. -/

def rule (p : Person) (name : Prop) (torn : Prop) := p=«shmuel-(amora)» ∧ (torn → name)

def distinct (name : Prop) (alias : Prop) := alias → ¬name

theorem appellationAlone (name : Prop) (alias : Prop) (torn : Prop) : rule «shmuel-(amora)» name torn → distinct name alias → alias → ¬torn := by
  unfold rule distinct at *
  grind

theorem noConverse  : rule «shmuel-(amora)» True False ∧ rule «shmuel-(amora)» True True := by
  unfold rule at *
  grind

end Talmud.AppellationExclusion
