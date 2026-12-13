import VerifiedTalmud.Catalog

namespace Talmud.FirstAdarScope
open Catalog

/- SOURCE: Jerusalem Talmud Shekalim 1:1:9.
MODELING: Use Rabban Shimon ben Gamliel's distinction for an observance applying in second Adar. The two exceptions retain their respective restrictions. Do not equate local practice with a formal ruling. -/

def first (p : Person) (second : Prop) (eulogy : Prop) (fasting : Prop) := p=«rabban-shimon-b-gamliel-(ii)» ∧ second ∧ (eulogy ∨ fasting)

theorem whatDiffers (second : Prop) (eulogy : Prop) (fasting : Prop) : second ∧ ¬first «rabban-shimon-b-gamliel-(ii)» second eulogy fasting ↔ second ∧ ¬eulogy ∧ ¬fasting := by
  unfold first at *
  grind

theorem sensitivityToMonth (second : Prop) (eulogy : Prop) (fasting : Prop) : eulogy ∨ fasting → (first «rabban-shimon-b-gamliel-(ii)» second eulogy fasting ↔ second) := by
  unfold first at *
  grind

end Talmud.FirstAdarScope
