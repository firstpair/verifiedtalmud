import VerifiedTalmud.Catalog

namespace Talmud.EligibilityObjection
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 7:6:2.
MODELING: Yirmeyah objects to taking legal widowhood or divorce as necessary for return in every case. Model the stated widow counterexample without endorsing the later disputed attributions. -/

def eligibilityObjection (p : Person) (widow : Prop) (divorce : Prop) (returns : Prop) := p=«rabbi-yirmeyah» ∧ (returns ∧ ¬(widow ∨ divorce))

theorem criterion (widow : Prop) (divorce : Prop) (returns : Prop) (h : eligibilityObjection «rabbi-yirmeyah» widow divorce returns) : ¬(returns → widow ∨ divorce) := by
  unfold eligibilityObjection at *
  grind

theorem consequence (widow : Prop) (returns : Prop) : eligibilityObjection «rabbi-yirmeyah» widow False returns ↔ returns ∧ ¬widow := by
  unfold eligibilityObjection at *
  grind

end Talmud.EligibilityObjection
