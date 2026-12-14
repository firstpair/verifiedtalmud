import VerifiedTalmud.Catalog

namespace Talmud.HornExplanations
open Catalog

/- SOURCE: Menachot 108a:2–4.
MODELING: Model the stated objections to three explanations as screens on accepting them. Passing does not guarantee adoption. -/

def yohanan (p : Person) (decay : Prop) := p=«rabbi-yochanan-b-napacha» ∧ decay

def another (contention : Prop) (allowMinority : Prop) := contention ∨ allowMinority

theorem uniqueCandidate (contention : Prop) (decay : Prop) (allowMinority : Prop) : yohanan «rabbi-yochanan-b-napacha» decay ∧ ¬another contention allowMinority ↔ decay ∧ ¬contention ∧ ¬allowMinority := by
  unfold yohanan another at *
  grind

theorem residualUncertainty (decay : Prop) : ¬decay → ¬yohanan «rabbi-yochanan-b-napacha» decay ∧ another True False ∧ another False True := by
  unfold yohanan another at *
  grind

end Talmud.HornExplanations
