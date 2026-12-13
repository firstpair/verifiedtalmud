import VerifiedTalmud.Catalog

namespace Talmud.WitnessDoubleAndFifth
open Catalog

/- SOURCE: Bava Kamma 108a:3–6.
MODELING: In Rava's proof take the post-witness admission to have no additional fifth despite double payment arising independently of the oath. Compare the two proposed exclusion grounds within an otherwise qualifying admission. -/

def caseFacts (p : Person) (oathCauses : Prop) (moneyCauses : Prop) (additional : Prop) := p=rava ∧ ¬oathCauses ∧ moneyCauses ∧ ¬additional

def oathTest (oathCauses : Prop) (additional : Prop) := additional ↔ ¬oathCauses

def debtTest (moneyCauses : Prop) (additional : Prop) := additional ↔ ¬moneyCauses

theorem rulingOutOneCause (oathCauses : Prop) (moneyCauses : Prop) (additional : Prop) : caseFacts rava oathCauses moneyCauses additional → ¬oathTest oathCauses additional ∧ debtTest moneyCauses additional := by
  unfold caseFacts oathTest debtTest at *
  grind

theorem generalDiscriminant (oathCauses : Prop) (moneyCauses : Prop) (additional : Prop) : ¬(oathTest oathCauses additional ↔ debtTest moneyCauses additional) ↔ ¬(oathCauses ↔ moneyCauses) := by
  unfold oathTest debtTest at *
  grind

end Talmud.WitnessDoubleAndFifth
