import VerifiedTalmud.Catalog

namespace Talmud.LeavenTwoScopeLimits
open Catalog

/- SOURCE: Pesachim 43a:14–17.
MODELING: Compare Nahman's limited reading of Meir with Yehuda's limited reading of Eliezer. Ruled marks scope reached by the cited precedent alone. Silence is not permission. -/

def meir (p : Person) (hardened : Prop) (ruled : Prop) := p=«rav-nachman-b-yaakov» ∧ (ruled ↔ hardened)

def eliezer (p : Person) (mixed : Prop) (ruled : Prop) := p=«rav-yehudah-b-yechezkel» ∧ (ruled ↔ mixed)

theorem whenBothArgumentsCoincide (hardened : Prop) (mixed : Prop) (ruled : Prop) : meir «rav-nachman-b-yaakov» hardened ruled → (eliezer «rav-yehudah-b-yechezkel» mixed ruled ↔ (hardened ↔ mixed)) := by
  unfold meir eliezer at *
  grind

theorem noCrossProof (hardened : Prop) (mixed : Prop) (ruled : Prop) : ¬(hardened ↔ mixed) → ruled → (meir «rav-nachman-b-yaakov» hardened ruled ↔ ¬eliezer «rav-yehudah-b-yechezkel» mixed ruled) := by
  unfold meir eliezer at *
  grind

end Talmud.LeavenTwoScopeLimits
