import VerifiedTalmud.Catalog

namespace Talmud.ChildrenAtAssembly
open Catalog

/- SOURCE: Jerusalem Talmud Sotah 3:4:6.
MODELING: Compare a direct instructional rationale with Eleazar ben Azaria's additional rationale of reward for those bringing children. Do not presume no child learns. -/

def instruction (learns : Prop) (hears : Prop) := learns ∨ hears

def wider (p : Person) (learns : Prop) (hears : Prop) (brought : Prop) (reward : Prop) := p=«rabbi-elazar-b-azaryah» ∧ (learns ∨ hears ∨ (brought ∧ reward))

theorem extraRationale (learns : Prop) (hears : Prop) (brought : Prop) (reward : Prop) : ¬instruction learns hears → (wider «rabbi-elazar-b-azaryah» learns hears brought reward ↔ brought ∧ reward) := by
  unfold instruction wider at *
  grind

theorem whenRewardIsDecisive (learns : Prop) (hears : Prop) (brought : Prop) : ¬(wider «rabbi-elazar-b-azaryah» learns hears brought True ↔ wider «rabbi-elazar-b-azaryah» learns hears brought False) ↔ brought ∧ ¬instruction learns hears := by
  unfold instruction wider at *
  grind

end Talmud.ChildrenAtAssembly
