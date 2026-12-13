import VerifiedTalmud.Catalog

namespace Talmud.BetrothalDating
open Catalog

/- SOURCE: Gittin 26b:7–9.
MODELING: Compare the two proposed rationales for dating a divorce under the initial objection. Only the property-yield rationale depends here on full marriage. -/

def kin (married : Prop) (betrothed : Prop) := married ∨ betrothed

def yieldTest (married : Prop) := married

theorem discriminatingCase (married : Prop) (betrothed : Prop) : ¬(kin married betrothed ↔ yieldTest married) ↔ betrothed ∧ ¬married := by
  unfold kin yieldTest at *
  grind

theorem uniformCoverage (married : Prop) (betrothed : Prop) : (kin married betrothed → yieldTest married) ↔ (betrothed → married) := by
  unfold kin yieldTest at *
  grind

end Talmud.BetrothalDating
