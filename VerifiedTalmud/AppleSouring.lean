import VerifiedTalmud.Catalog

namespace Talmud.AppleSouring
open Catalog

/- SOURCE: Jerusalem Talmud Challah 1:1:5.
MODELING: Within the souring discussion take juice and pulp as the two agents. Yose permits either. Under the reported distinction only juice is disputed. -/

def yose (p : Person) (allowed : Prop) := p=«rabbi-yose-b-chalafta» ∧ allowed

def others (juice : Prop) (allowed : Prop) := allowed ↔ ¬juice

theorem sharedPermission (juice : Prop) (allowed : Prop) : yose «rabbi-yose-b-chalafta» allowed ∧ others juice allowed ↔ allowed ∧ ¬juice := by
  unfold yose others at *
  grind

theorem locatingARejection (juice : Prop) (allowed : Prop) : (yose «rabbi-yose-b-chalafta» allowed ∨ others juice allowed) → ¬allowed → juice ∧ ¬yose «rabbi-yose-b-chalafta» allowed := by
  unfold yose others at *
  grind

end Talmud.AppleSouring
