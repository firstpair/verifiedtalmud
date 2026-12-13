import VerifiedTalmud.Catalog

namespace Talmud.InheritanceBridge
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 4:7:3.
MODELING: Samuel denies property acquisition through the declaration alone. Eleazar ben Arakh’s complete acquisition entails a contrary result only with a bridge to inheritance. -/

def estate (p : Person) (inherits : Prop) := p=«shmuel-(amora)» ∧ ¬inherits

def status (p : Person) (full : Prop) := p=«rabbi-elazar-b-arakh» ∧ full

theorem missingBridge (full : Prop) (inherits : Prop) : estate «shmuel-(amora)» inherits → status «rabbi-elazar-b-arakh» full → ¬(full → inherits) := by
  unfold estate status at *
  grind

theorem bridgeConsequence (full : Prop) (inherits : Prop) : (full → inherits) → ¬(estate «shmuel-(amora)» inherits ∧ status «rabbi-elazar-b-arakh» full) := by
  unfold estate status at *
  grind

end Talmud.InheritanceBridge
