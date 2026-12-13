import VerifiedTalmud.Catalog

namespace Talmud.FlowBoundary
open Catalog

/- SOURCE: Sanhedrin 87b:5–6.
MODELING: At the transition into the pure interval compare Rav's statutory change with the cessation condition in the two-source reading. This is ritual classification only. -/

def singleSource (p : Person) (newPeriod : Prop) := p=rav ∧ newPeriod

def dual (newPeriod : Prop) (ceased : Prop) := newPeriod ∧ ceased

theorem continuousCase (newPeriod : Prop) (ceased : Prop) : singleSource rav newPeriod ∧ ¬dual newPeriod ceased ↔ newPeriod ∧ ¬ceased := by
  unfold singleSource dual at *
  grind

theorem valueOfCessation (newPeriod : Prop) : singleSource rav newPeriod ↔ ¬(dual newPeriod False ↔ dual newPeriod True) := by
  unfold singleSource dual at *
  grind

end Talmud.FlowBoundary
