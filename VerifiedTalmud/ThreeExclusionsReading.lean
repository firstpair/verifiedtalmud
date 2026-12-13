import VerifiedTalmud.Catalog

namespace Talmud.ThreeExclusionsReading
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 4:4:4.
MODELING: Jonah’s clarification leaves assignment excluded even under the initial-payment interpretation. Compare the remaining exclusions separately. -/

def bar (p : Person) (assignment : Prop) (waiting : Prop) (engaged : Prop) := p=«rabbi-yonah» ∧ (assignment ∨ waiting ∨ engaged)

def weaker (assignment : Prop) (waiting : Prop) (engaged : Prop) (earlyMoney : Prop) := (assignment ∧ ¬earlyMoney) ∨ waiting ∨ engaged

theorem earlyPaymentContrast (assignment : Prop) (waiting : Prop) (engaged : Prop) (earlyMoney : Prop) : bar «rabbi-yonah» assignment waiting engaged ∧ ¬weaker assignment waiting engaged earlyMoney ↔ assignment ∧ earlyMoney ∧ ¬waiting ∧ ¬engaged := by
  unfold bar weaker at *
  grind

theorem otherExclusions (assignment : Prop) (waiting : Prop) (engaged : Prop) (earlyMoney : Prop) : waiting ∨ engaged → bar «rabbi-yonah» assignment waiting engaged ∧ weaker assignment waiting engaged earlyMoney := by
  unfold bar weaker at *
  grind

end Talmud.ThreeExclusionsReading
