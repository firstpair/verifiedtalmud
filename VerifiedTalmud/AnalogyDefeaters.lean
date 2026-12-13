import VerifiedTalmud.Catalog

namespace Talmud.AnalogyDefeaters
open Catalog

/- SOURCE: Menachot 64a:8–10.
MODELING: Reconstruct the two objections to treating avoidable extra effort alike. Deterrence is the future-witness concern and service denotes the special Temple justification. Extra means extra effort allowed. -/

def first (possible : Prop) (deterrence : Prop) (extra : Prop) := possible ∧ ¬deterrence → ¬extra

def second (p : Person) (possible : Prop) (service : Prop) (extra : Prop) := p=«rabbi-yose-b-chalafta» ∧ (possible ∧ ¬service → ¬extra)

theorem doubleBurden (possible : Prop) (deterrence : Prop) (service : Prop) (extra : Prop) : first possible deterrence extra → second «rabbi-yose-b-chalafta» possible service extra → possible → extra → deterrence ∧ service := by
  unfold first second at *
  grind

theorem discriminatingCase (possible : Prop) (deterrence : Prop) (service : Prop) (extra : Prop) : service → ¬deterrence → (¬(first possible deterrence extra ↔ second «rabbi-yose-b-chalafta» possible service extra) ↔ possible ∧ extra) := by
  unfold first second at *
  grind

end Talmud.AnalogyDefeaters
