import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.OrphanPropertyTransfer
open Catalog

/- SOURCE: Gittin 52a:16–18.
MODELING: Distinguish Rav Nahman's recognition of the guardian from Shmuel's necessary condition for transfer. Payment is not assumed sufficient. -/

def steward (p : Person) (entrusted : Prop) (authorized : Prop) := p=«rav-nachman-b-yaakov» ∧ (entrusted → authorized)

def transfer (p : Person) (paid : Prop) (acquired : Prop) := p=«shmuel-(amora)» ∧ (acquired → paid)

def attribution18 : List String := ["אמר", "להו", "א\"כ", "היינו", "דרב", "חנילאי", "בר", "אידי", "אמר", "שמואל", "דאמר", "רב", "חנילאי", "בר", "אידי", "אמר", "שמואל", "נכסי", "יתומין", "הרי", "הן", "כהקדש", "ולא", "מקני", "אלא", "בכספא"]

def participant (p : Person) : Bool :=
  if p = «rav-hanilai-b-idi» then decide ((attribution18.drop 4).take 4 = ["דרב", "חנילאי", "בר", "אידי"]) else
  false

theorem incompleteSale (entrusted : Prop) (authorized : Prop) (paid : Prop) (acquired : Prop) : (participant «rav-hanilai-b-idi» = true) ∧
    (steward «rav-nachman-b-yaakov» entrusted authorized → transfer «shmuel-(amora)» paid acquired → entrusted → ¬paid → authorized ∧ ¬acquired) := by
  refine ⟨by decide, ?_⟩
  unfold steward transfer at *
  grind

theorem independentGaps (entrusted : Prop) (authorized : Prop) (paid : Prop) (acquired : Prop) : (participant «rav-hanilai-b-idi» = true) ∧
    (steward «rav-nachman-b-yaakov» entrusted authorized → transfer «shmuel-(amora)» paid acquired → acquired → ¬authorized → paid ∧ ¬entrusted) := by
  refine ⟨by decide, ?_⟩
  unfold steward transfer at *
  grind

end Talmud.OrphanPropertyTransfer
