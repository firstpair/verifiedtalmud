import VerifiedTalmud.Catalog

namespace Talmud.InverseProximity
open Catalog

/- SOURCE: Zevachim 32a:9–12.
MODELING: Compare the opposite directions in Ḥisda’s version and the earlier version of the purity analogy. Treat each direction as a conditional on two requirements. -/

def inverseProximity (p : Person) (laying : Prop) (other : Prop) := p=«rav-chisda» ∧ (other → laying)

theorem criterion (laying : Prop) (other : Prop) : ¬inverseProximity «rav-chisda» laying other ↔ other ∧ ¬laying := by
  unfold inverseProximity at *
  grind

theorem consequence (laying : Prop) (other : Prop) : inverseProximity «rav-chisda» laying other ∧ inverseProximity «rav-chisda» other laying ↔ (laying ↔ other) := by
  unfold inverseProximity at *
  grind

end Talmud.InverseProximity
