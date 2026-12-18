import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.WindfallsAndHeap
open Catalog

/- SOURCE: Berakhot 40b:23–24.
MODELING: Use the analogy reported via Yohanan for a definite obligation triggered by collection into a heap. Restrict the test to the windfall example and distinguish uncertainty about previous tithing. -/

def exemption (abandoned : Prop) (due : Prop) := abandoned → ¬due

def trigger (p : Person) (piled : Prop) (certain : Prop) (due : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (piled ∧ certain → due)

def attribution24 : List String := ["הכא", "במאי", "עסקינן", "שעשאן", "גורן", "דא\"ר", "יצחק", "א\"ר", "יוחנן", "משום", "ר'", "אליעזר", "בן", "יעקב", "הלקט", "והשכחה", "והפאה", "שעשאן", "גורן", "הוקבעו", "למעשר"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((attribution24.drop 5).take 2 = ["דא\"ר", "יצחק"]) else
  if p = «eliezer-ben-yaakov-berakhot» then decide ((attribution24.drop 10).take 4 = ["ר'", "אליעזר", "בן", "יעקב"]) else
  false

theorem unrestrictedExemptionFails (abandoned : Prop) (piled : Prop) (certain : Prop) (due : Prop) : (participant «rabbi-yitzhak» = true ∧
     participant «eliezer-ben-yaakov-berakhot» = true) ∧
    (trigger «rabbi-yochanan-b-napacha» piled certain due → abandoned → piled → certain → ¬exemption abandoned due) := by
  refine ⟨by decide, ?_⟩
  unfold exemption trigger at *
  grind

theorem limitsOfInference (abandoned : Prop) (piled : Prop) (certain : Prop) : (participant «rabbi-yitzhak» = true ∧
     participant «eliezer-ben-yaakov-berakhot» = true) ∧
    (abandoned → certain → ((∃ d : Prop, exemption abandoned d ∧ trigger «rabbi-yochanan-b-napacha» piled certain d) ↔ ¬piled)) := by
  refine ⟨by decide, ?_⟩
  unfold exemption trigger
  intro ha hb
  constructor
  · grind
  · intro h
    exact ⟨False,by grind⟩

end Talmud.WindfallsAndHeap
