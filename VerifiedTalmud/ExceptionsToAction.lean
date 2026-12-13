import VerifiedTalmud.Catalog

namespace Talmud.ExceptionsToAction
open Catalog

/- SOURCE: Makkot 16a:7–9.
MODELING: Use only the action requirement in the saying from Rabbi Yose HaGelili and its three stated exceptions. The separate own-view and teacher-view distinction prevents transferring it indiscriminately to every report. -/

def passes (p : Person) (act : Prop) (oath : Prop) (exchange : Prop) (curse : Prop) := p=«rabbi-yose-hagelili» ∧ (act ∨ oath ∨ exchange ∨ curse)

theorem witnessToAnException (act : Prop) (oath : Prop) (exchange : Prop) (curse : Prop) : ¬act → (passes «rabbi-yose-hagelili» act oath exchange curse ↔ oath ∨ exchange ∨ curse) := by
  unfold passes at *
  grind

theorem effectOfOmittingOne (act : Prop) (oath : Prop) (exchange : Prop) (curse : Prop) : passes «rabbi-yose-hagelili» act oath exchange curse ∧ ¬passes «rabbi-yose-hagelili» act False exchange curse ↔ oath ∧ ¬act ∧ ¬exchange ∧ ¬curse := by
  unfold passes at *
  grind

end Talmud.ExceptionsToAction
