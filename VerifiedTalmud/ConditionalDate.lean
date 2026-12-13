import VerifiedTalmud.Catalog

namespace Talmud.ConditionalDate
open Catalog

/- SOURCE: Kiddushin 60b:8–10.
MODELING: Yohanan’s report distinguishes on condition from today and after death. Test whether the two reports require disagreement, taking the second wording as disputed. -/

def conditionalDate (p : Person) (onCondition : Prop) (afterDeath : Prop) (disputed : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((onCondition → ¬disputed) ∧ (afterDeath → disputed))

theorem criterion (onCondition : Prop) (afterDeath : Prop) (disputed : Prop) (h : conditionalDate «rabbi-yochanan-b-napacha» onCondition afterDeath disputed) : ¬(onCondition ∧ afterDeath) := by
  unfold conditionalDate at *
  grind

theorem consequence (onCondition : Prop) (afterDeath : Prop) (disputed : Prop) (h : conditionalDate «rabbi-yochanan-b-napacha» onCondition afterDeath disputed) (k : onCondition ∨ afterDeath) : disputed ↔ afterDeath := by
  unfold conditionalDate at *
  grind

end Talmud.ConditionalDate
