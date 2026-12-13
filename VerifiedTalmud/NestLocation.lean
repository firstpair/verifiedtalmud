import VerifiedTalmud.Catalog

namespace Talmud.NestLocation
open Catalog

/- SOURCE: Chullin 139b:4–6.
MODELING: Consider otherwise qualifying nests and distinguish possession of the nest from ownership of land. Encounter rather than an obligation to seek is the starting condition. -/

def scope (encountered : Prop) (controlled : Prop) := encountered ∧ ¬controlled

def publicOnly (encountered : Prop) (privateGround : Prop) := encountered ∧ ¬privateGround

theorem privateCounterexample (encountered : Prop) (controlled : Prop) (privateGround : Prop) : scope encountered controlled ∧ ¬publicOnly encountered privateGround ↔ encountered ∧ privateGround ∧ ¬controlled := by
  unfold scope publicOnly at *
  grind

theorem roleOfPossession (encountered : Prop) (controlled : Prop) (privateGround : Prop) : encountered → ((scope encountered controlled ↔ publicOnly encountered privateGround) ↔ (controlled ↔ privateGround)) := by
  unfold scope publicOnly at *
  grind

end Talmud.NestLocation
