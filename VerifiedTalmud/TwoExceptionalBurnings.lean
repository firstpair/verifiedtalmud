import VerifiedTalmud.Catalog

namespace Talmud.TwoExceptionalBurnings
open Catalog

/- SOURCE: Pesachim 15b:10–13.
MODELING: Model the two defeaters to the attempted supports. The restricted rule is a logical countermodel only. The two explanations involve rabbinic impurity and the characterization as dust respectively. -/

def restricted (rabbinic : Prop) (dust : Prop) (joint : Prop) := joint ↔ rabbinic ∨ dust

def proposed (joint : Prop) := joint

theorem compatiblePositiveCases  : restricted True False True ∧ restricted False True True ∧ restricted False False False := by
  unfold restricted at *
  grind

theorem aSeparatingObservation (rabbinic : Prop) (dust : Prop) (joint : Prop) : proposed joint ∧ ¬restricted rabbinic dust joint ↔ joint ∧ ¬rabbinic ∧ ¬dust := by
  unfold restricted proposed at *
  grind

end Talmud.TwoExceptionalBurnings
