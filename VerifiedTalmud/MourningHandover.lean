import VerifiedTalmud.Catalog

namespace Talmud.MourningHandover
open Catalog

/- SOURCE: Jerusalem Talmud Moed Katan 3:5:9.
MODELING: Separate the Sabbath bundle of concessions from the meal concession on handover. Use the broader bundle, not a single permission, in the inference endorsed by Joshua ben Levi. -/

def cases (sabbath : Prop) (publicCare : Prop) (meals : Prop) (allEase : Prop) := (sabbath → allEase) ∧ (allEase ∨ publicCare → meals)

def reason (p : Person) (allEase : Prop) (duties : Prop) := p=«rabban-shimon-b-gamliel-(ii)» ∧ (allEase → duties)

theorem sabbathExtension (sabbath : Prop) (publicCare : Prop) (meals : Prop) (allEase : Prop) (duties : Prop) : cases sabbath publicCare meals allEase → reason «rabban-shimon-b-gamliel-(ii)» allEase duties → sabbath → meals ∧ duties := by
  unfold cases reason at *
  grind

theorem handoverInsufficient  : cases False True True False ∧ reason «rabban-shimon-b-gamliel-(ii)» False True ∧ reason «rabban-shimon-b-gamliel-(ii)» False False := by
  unfold cases reason at *
  grind

end Talmud.MourningHandover
