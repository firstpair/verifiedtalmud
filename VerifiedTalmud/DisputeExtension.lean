import VerifiedTalmud.Catalog

namespace Talmud.DisputeExtension
open Catalog

/- SOURCE: Chullin 73b:3–4.
MODELING: The revised report distinguishes disagreement about the fetal limb from extension to the animal's own limb. Encode occurrence of a dispute rather than the outcome. -/

def disputeExtension (p : Person) (fetal : Prop) (own : Prop) :=
 (p=«rabbi-shimon-b-lakish» ∧ (fetal ∨ own)) ∨ (p=«rabbi-yochanan-b-napacha» ∧ (fetal))

theorem contrast (fetal : Prop) (own : Prop) : disputeExtension «rabbi-shimon-b-lakish» fetal own ∧ ¬disputeExtension «rabbi-yochanan-b-napacha» fetal own ↔ own ∧ ¬fetal := by
  have ne : «rabbi-shimon-b-lakish» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold disputeExtension; grind

theorem intersection (fetal : Prop) (own : Prop) : disputeExtension «rabbi-shimon-b-lakish» fetal own ∧ disputeExtension «rabbi-yochanan-b-napacha» fetal own ↔ fetal := by
  have ne : «rabbi-shimon-b-lakish» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold disputeExtension; grind

end Talmud.DisputeExtension
