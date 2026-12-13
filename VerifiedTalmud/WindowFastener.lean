import VerifiedTalmud.Catalog

namespace Talmud.WindowFastener
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 17:3:2.
MODELING: Compare the proposed tied-and-hanging requirement for a prepared window stopper with Rabban Shimon ben Gamliel’s allowance based on preparation alone. -/

def windowFastener (p : Person) (prepared : Prop) (tied : Prop) (hanging : Prop) := p=«rabban-shimon-b-gamliel-(ii)» ∧ (prepared ∧ ¬(tied ∧ hanging))

theorem criterion (prepared : Prop) (tied : Prop) (hanging : Prop) (t : tied) : windowFastener «rabban-shimon-b-gamliel-(ii)» prepared tied hanging ↔ prepared ∧ ¬hanging := by
  unfold windowFastener at *
  grind

theorem consequence (prepared : Prop) (tied : Prop) (hanging : Prop) : windowFastener «rabban-shimon-b-gamliel-(ii)» prepared tied hanging ∧ ¬windowFastener «rabban-shimon-b-gamliel-(ii)» prepared tied True ↔ prepared ∧ tied ∧ ¬hanging := by
  unfold windowFastener at *
  grind

end Talmud.WindowFastener
