import VerifiedTalmud.Catalog

namespace Talmud.EligibleConsumer
open Catalog

/- SOURCE: Jerusalem Talmud Eruvin 3:1:9.
MODELING: Compare the cited loaf cases using current fitness for consumption by someone. Contrast the physical closure criterion for an alley in Eleazar's reply. Future release from a dedication is left aside. -/

def eruv (owner : Prop) (other : Prop) := owner ∨ other

def alley (p : Person) (closed : Prop) := p=«rabbi-elazar-b-pedat» ∧ closed

theorem independentUsability (owner : Prop) (other : Prop) (closed : Prop) : ¬owner → (¬(eruv owner other ↔ alley «rabbi-elazar-b-pedat» closed) ↔ ¬(other ↔ closed)) := by
  unfold eruv alley at *
  grind

theorem physicalSufficiency (owner : Prop) (other : Prop) (closed : Prop) : alley «rabbi-elazar-b-pedat» closed ∧ ¬eruv owner other ↔ closed ∧ ¬owner ∧ ¬other := by
  unfold eruv alley at *
  grind

end Talmud.EligibleConsumer
