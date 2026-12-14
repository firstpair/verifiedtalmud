import VerifiedTalmud.Catalog

namespace Talmud.VineyardAndGraft
open Catalog

/- SOURCE: Kiddushin 39a:7.
MODELING: Distinguish Torah status from rabbinic-only status outside the land in the proposed resolution. Restrict Yohanan's report to grafting. -/

def reported (p : Person) (graft : Prop) (torah : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (graft → torah)

def objection (vine : Prop) (torah : Prop) := vine → ¬torah

theorem obstruction (graft : Prop) (vine : Prop) (torah : Prop) : reported «rabbi-yochanan-b-napacha» graft torah → objection vine torah → ¬(vine ∧ graft) := by
  unfold reported objection at *
  grind

theorem residualFreedom (graft : Prop) (vine : Prop) : (reported «rabbi-yochanan-b-napacha» graft True ∧ objection vine True ∧ reported «rabbi-yochanan-b-napacha» graft False ∧ objection vine False) ↔ ¬graft ∧ ¬vine := by
  unfold reported objection at *
  grind

end Talmud.VineyardAndGraft
