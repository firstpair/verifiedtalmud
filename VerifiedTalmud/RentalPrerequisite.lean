import VerifiedTalmud.Catalog

namespace Talmud.RentalPrerequisite
open Catalog

/- SOURCE: Eruvin 62a:6.
MODELING: Use Meir's one-resident case. Test rental as a necessary condition for either proposed remedy to be effective, without assuming sufficiency. -/

def rule (p : Person) (eruv : Prop) (waiver : Prop) (rental : Prop) := p=«rabbi-meir» ∧ (eruv → rental) ∧ (waiver → rental)

theorem neitherBypass (eruv : Prop) (waiver : Prop) (rental : Prop) : rule «rabbi-meir» eruv waiver rental → ¬rental → ¬(eruv ∨ waiver) := by
  unfold rule at *
  grind

theorem noAutomaticRemedy (rental : Prop) : rental → ∀ a b : Prop, rule «rabbi-meir» a b rental := by
  unfold rule at *
  grind

end Talmud.RentalPrerequisite
