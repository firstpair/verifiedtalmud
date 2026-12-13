import VerifiedTalmud.Catalog

namespace Talmud.ScholarSupport
open Catalog

/- SOURCE: Pesachim 53b:9.
MODELING: Yose bar Avin supplies Theodosius’s case and Yohanan the conditional. Do not infer the material form of support beyond the report. -/

def caseFact (p : Person) (contributed : Prop) := p=«todos» ∧ contributed

def promise (p : Person) (contributed : Prop) (reward : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (contributed → reward)

theorem applyPromise (contributed : Prop) (reward : Prop) : caseFact «todos» contributed → promise «rabbi-yochanan-b-napacha» contributed reward → reward := by
  unfold caseFact promise at *
  grind

theorem converseGap (reward : Prop) : reward → promise «rabbi-yochanan-b-napacha» False reward ∧ ¬caseFact «todos» False := by
  unfold caseFact promise at *
  grind

end Talmud.ScholarSupport
