import VerifiedTalmud.Catalog

namespace Talmud.FunctionalYouth
open Catalog

/- SOURCE: Chullin 24b:3–4.
MODELING: Take Yose's exemption on the young and healthy case, with youth decided by the reported shoe test. Compare a hypothetical strict age cap. Do not infer health from the narrative. -/

def functional (p : Person) (healthy : Prop) (capable : Prop) := p=«rabbi-yose-b-chalafta» ∧ healthy ∧ capable

def calendar (years : Nat) (limit : Nat) (healthy : Prop) := healthy ∧ years<limit

theorem eightyYearCounterexample (years : Nat) (limit : Nat) (healthy : Prop) (capable : Prop) : years=80 → capable → healthy → limit≤80 → functional «rabbi-yose-b-chalafta» healthy capable ∧ ¬calendar years limit healthy := by
  unfold functional calendar at *
  grind

theorem noUniformAgeSurrogate (years : Nat) (limit : Nat) (healthy : Prop) : healthy → ¬((calendar years limit healthy ↔ functional «rabbi-yose-b-chalafta» healthy True) ∧ (calendar years limit healthy ↔ functional «rabbi-yose-b-chalafta» healthy False)) := by
  unfold functional calendar at *
  grind

end Talmud.FunctionalYouth
