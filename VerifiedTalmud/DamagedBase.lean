import VerifiedTalmud.Catalog

namespace Talmud.DamagedBase
open Catalog

/- SOURCE: Avodah Zarah 53b:16–17.
MODELING: Compare only a platform still intact or damaged, presupposing prior use. The disputed permission after damage is independent of the rule for fragments. -/

def damagedBase (p : Person) (used : Prop) (damaged : Prop) :=
 (p=rav ∧ (used)) ∨ (p=«rabbi-yochanan-b-napacha» ∧ (used ∧ ¬damaged))

theorem contrast (used : Prop) (damaged : Prop) : damagedBase rav used damaged ∧ ¬damagedBase «rabbi-yochanan-b-napacha» used damaged ↔ used ∧ damaged := by
  have ne : rav ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold damagedBase; grind

theorem intersection (used : Prop) (damaged : Prop) : damagedBase rav used damaged ∧ damagedBase «rabbi-yochanan-b-napacha» used damaged ↔ used ∧ ¬damaged := by
  have ne : rav ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold damagedBase; grind

end Talmud.DamagedBase
