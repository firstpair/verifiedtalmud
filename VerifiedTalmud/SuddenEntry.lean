import VerifiedTalmud.Catalog

namespace Talmud.SuddenEntry
open Catalog

/- SOURCE: Pesachim 112a:9–10.
MODELING: Model Akiva’s advice to his son by the comparison between entering one’s own and another’s home. Variables mean that sudden entry is permissible. -/

def advice (p : Person) (own : Prop) := p=Person.akiva ∧ ¬own

def ordering (own : Prop) (other : Prop) := other → own

theorem derivedCounsel (own : Prop) (other : Prop) : advice Person.akiva own → ordering own other → ¬(own ∨ other) := by
  unfold advice ordering at *
  grind

theorem directionMatters (own : Prop) (other : Prop) : advice Person.akiva own → ((own → other) ∧ ¬ordering own other ↔ other) := by
  unfold advice ordering at *
  grind

end Talmud.SuddenEntry
