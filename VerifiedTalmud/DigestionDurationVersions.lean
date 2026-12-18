import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.DigestionDurationVersions
open Catalog

/- SOURCE: Berakhot 53b:21–23.
MODELING: Follow the English allocation of Lakish's two reports. Test a strict elapsed-time bound for the larger meal and thirst from eating for the smaller. Johanan's hunger criterion is separate. -/

def hunger (p : Person) (hungry : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ¬hungry

def measure (p : Person) (elapsed : Nat) (fourMil : Nat) (thirsty : Prop) (large : Prop) := p=«rabbi-shimon-b-lakish» ∧ ((large ∧ elapsed<fourMil) ∨ (¬large ∧ thirsty))

def attribution22 : List String := ["א\"ל", "רב", "יימר", "בר", "שלמיא", "למר", "זוטרא", "ואמרי", "לה", "רב", "יימר", "בר", "שיזבי", "למר", "זוטרא", "מי", "אמר", "ריש", "לקיש", "הכי", "והאמר", "רב", "אמי", "אמר", "ריש", "לקיש", "כמה", "שיעור", "עכול", "כדי", "להלך", "ארבע", "מילין"]

def participant (p : Person) : Bool :=
  if p = «rav-yeimar-b-shelemya» then decide ((attribution22.drop 1).take 4 = ["רב", "יימר", "בר", "שלמיא"]) else
  if p = «rav-yeimar-b-sheizevi» then decide ((attribution22.drop 9).take 4 = ["רב", "יימר", "בר", "שיזבי"]) else
  if p = «mar-zutra» then decide ((attribution22.drop 5).take 3 = ["למר", "זוטרא", "ואמרי"]) else
  if p = «rav-ami-berakhot-53b» then decide ((attribution22.drop 21).take 2 = ["רב", "אמי"]) else
  false

theorem largerMealContrast (elapsed : Nat) (fourMil : Nat) (hungry : Prop) (thirsty : Prop) (large : Prop) : (participant «rav-yeimar-b-shelemya» = true ∧
     participant «rav-yeimar-b-sheizevi» = true ∧
     participant «mar-zutra» = true ∧
     participant «rav-ami-berakhot-53b» = true) ∧
    (large → ¬hungry → (hunger «rabbi-yochanan-b-napacha» hungry ∧ ¬measure «rabbi-shimon-b-lakish» elapsed fourMil thirsty large ↔ fourMil≤elapsed)) := by
  refine ⟨by decide, ?_⟩
  unfold hunger measure at *
  grind

theorem whenMealSizeMatters (elapsed : Nat) (fourMil : Nat) (thirsty : Prop) : (participant «rav-yeimar-b-shelemya» = true ∧
     participant «rav-yeimar-b-sheizevi» = true ∧
     participant «mar-zutra» = true ∧
     participant «rav-ami-berakhot-53b» = true) ∧
    (¬(measure «rabbi-shimon-b-lakish» elapsed fourMil thirsty True ↔ measure «rabbi-shimon-b-lakish» elapsed fourMil thirsty False) ↔ ¬(thirsty ↔ elapsed<fourMil)) := by
  refine ⟨by decide, ?_⟩
  unfold measure at *
  grind

end Talmud.DigestionDurationVersions
