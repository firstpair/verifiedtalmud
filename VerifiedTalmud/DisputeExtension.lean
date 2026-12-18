import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.DisputeExtension
open Catalog

/- SOURCE: Chullin 73b:3–4.
MODELING: The revised report distinguishes disagreement about the fetal limb from extension to the animal's own limb. Encode occurrence of a dispute rather than the outcome. -/

def disputeExtension (p : Person) (fetal : Prop) (own : Prop) :=
 (p=«rabbi-shimon-b-lakish» ∧ (fetal ∨ own)) ∨ (p=«rabbi-yochanan-b-napacha» ∧ (fetal))

def attribution4 : List String := ["א\"ר", "יוסי", "בר'", "חנינא", "מ\"ט", "דרבי", "יוחנן", "אליבא", "דר\"מ", "האי", "גופה", "והאי", "לאו", "גופה"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((attribution4.drop 1).take 3 = ["יוסי", "בר'", "חנינא"]) else
  if p = «rabbi-meir» then decide ((attribution4.drop 8).take 1 = ["דר\"מ"]) else
  false

theorem contrast (fetal : Prop) (own : Prop) : (participant «rabbi-yose-b-chanina» = true ∧
     participant «rabbi-meir» = true) ∧
    (disputeExtension «rabbi-shimon-b-lakish» fetal own ∧ ¬disputeExtension «rabbi-yochanan-b-napacha» fetal own ↔ own ∧ ¬fetal) := by
  refine ⟨by decide, ?_⟩
  have ne : «rabbi-shimon-b-lakish» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold disputeExtension; grind

theorem intersection (fetal : Prop) (own : Prop) : (participant «rabbi-yose-b-chanina» = true ∧
     participant «rabbi-meir» = true) ∧
    (disputeExtension «rabbi-shimon-b-lakish» fetal own ∧ disputeExtension «rabbi-yochanan-b-napacha» fetal own ↔ fetal) := by
  refine ⟨by decide, ?_⟩
  have ne : «rabbi-shimon-b-lakish» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold disputeExtension; grind

end Talmud.DisputeExtension
