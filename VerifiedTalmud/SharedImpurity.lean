import VerifiedTalmud.Catalog

namespace Talmud.SharedImpurity
open Catalog

/- SOURCE: Nazir 63a:4–8.
MODELING: Test the public-road explanation of Reish Lakish before the appeal to tradition. Contrast personal knowledge with knowledge anywhere. -/

def sharedImpurity (p : Person) (nearby : Prop) (remote : Prop) := p=«rabbi-shimon-b-lakish» ∧ (¬(nearby ∨ remote))

theorem criterion (nearby : Prop) (remote : Prop) : ¬nearby ∧ ¬sharedImpurity «rabbi-shimon-b-lakish» nearby remote ↔ ¬nearby ∧ remote := by
  unfold sharedImpurity at *
  grind

theorem consequence (nearby : Prop) (remote : Prop) (extra : Prop) : sharedImpurity «rabbi-shimon-b-lakish» nearby remote ∧ ¬sharedImpurity «rabbi-shimon-b-lakish» nearby (remote ∨ extra) ↔ sharedImpurity «rabbi-shimon-b-lakish» nearby remote ∧ extra := by
  unfold sharedImpurity at *
  grind

end Talmud.SharedImpurity
