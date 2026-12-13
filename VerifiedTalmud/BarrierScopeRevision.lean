import VerifiedTalmud.Catalog

namespace Talmud.BarrierScopeRevision
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 16:6:3.
MODELING: Compare the first reconstruction of the disagreement with the enlarged scope inferred from Zeira's attribution. Record disagreement rather than a practical ruling. -/

def former (vessel : Prop) := vessel

def revised (p : Person) (vessel : Prop) (water : Prop) := p=«rav-zera» ∧ (vessel ∨ water)

theorem newWitness (vessel : Prop) (water : Prop) : revised «rav-zera» vessel water ∧ ¬former vessel ↔ water ∧ ¬vessel := by
  unfold former revised at *
  grind

theorem indistinguishableCombinations (vessel : Prop) : vessel → revised «rav-zera» vessel False ∧ revised «rav-zera» vessel True ∧ former vessel := by
  unfold former revised at *
  grind

end Talmud.BarrierScopeRevision
