import VerifiedTalmud.Catalog

namespace Talmud.MixedWater
open Catalog

/- SOURCE: Chullin 26a:4–7.
MODELING: Compare the first opinion with Yohanan ben Nuri for a three-log mixture one kortov short before completion. Test effects of water appearance and actual water content separately. -/

def spoils (p : Person) (appearance full : Prop) := p=«rabbi-yohanan-b-nuri» ∧ appearance ∧ full

theorem switch (a b : Prop) : spoils «rabbi-yohanan-b-nuri» a True ∧ ¬spoils «rabbi-yohanan-b-nuri» b True ↔ a ∧ ¬b := by
  unfold spoils at *
  grind

theorem gap (a actual : Prop) : spoils «rabbi-yohanan-b-nuri» a True ∧ ¬(a ∧ actual) ↔ a ∧ ¬actual := by
  unfold spoils at *
  grind

end Talmud.MixedWater
