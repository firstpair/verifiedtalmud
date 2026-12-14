import VerifiedTalmud.Catalog

namespace Talmud.TwoFireAssessments
open Catalog

/- SOURCE: Bava Kamma 59b:14–15.
MODELING: Contrast Lakish's report and Yohanan on civil responsibility. Restrict to the two basic cases without treating extra conditions in the incomplete final clause as sufficient. -/

def first (p : Person) (flame : Prop) (liable : Prop) := p=«rabbi-shimon-b-lakish» ∧ (liable ↔ flame)

def second (p : Person) (extra : Prop) (liable : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (liable → extra)

theorem compatibilityCondition (flame : Prop) (extra : Prop) (liable : Prop) : first «rabbi-shimon-b-lakish» flame liable → (second «rabbi-yochanan-b-napacha» extra liable ↔ (flame → extra)) := by
  unfold first second at *
  grind

theorem reversalImpossible (flame : Prop) (extra : Prop) (liable : Prop) : ¬extra → flame → (first «rabbi-shimon-b-lakish» flame liable ↔ ¬second «rabbi-yochanan-b-napacha» extra liable) := by
  unfold first second at *
  grind

end Talmud.TwoFireAssessments
