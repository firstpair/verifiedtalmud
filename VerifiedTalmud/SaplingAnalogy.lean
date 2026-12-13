import VerifiedTalmud.Catalog

namespace Talmud.SaplingAnalogy
open Catalog

/- SOURCE: Bava Kamma 90b:4–5.
MODELING: Use Akiva’s sapling comparison. Cutting one’s own saplings is exempt but not permitted. A different actor is liable. No broader equation of permission and exemption is presumed. -/

def contrast (p : Person) (owner : Prop) (permitted : Prop) (liable : Prop) := p=Person.akiva ∧ (owner → ¬permitted ∧ ¬liable) ∧ (¬owner → liable)

theorem exemptionIsNotPermission (owner : Prop) (permitted : Prop) (liable : Prop) : contrast Person.akiva owner permitted liable → ¬liable → owner ∧ ¬permitted := by
  unfold contrast at *
  grind

theorem independentResponsibility  : contrast Person.akiva True False False ∧ contrast Person.akiva False False True ∧ ¬contrast Person.akiva False False False := by
  unfold contrast at *
  grind

end Talmud.SaplingAnalogy
