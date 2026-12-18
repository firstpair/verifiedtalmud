import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ThresholdReverence
open Catalog

/- SOURCE: Avodah Zarah 41b:3–5.
MODELING: Test the inference against Lakish's suggested transfer of reverence. The alternatives for avoidance are modeled exhaustively only within the objection. -/

def observation (threshold : Prop) (idol : Prop) (avoided : Prop) := avoided ↔ threshold ∨ idol

def transfer (p : Person) (threshold : Prop) (idol : Prop) := p=«rabbi-shimon-b-lakish» ∧ threshold ∧ ¬idol

def attribution3 : List String := ["רבי", "יוחנן", "אמר", "אסורה", "דהא", "לא", "בטלה", "רשב\"ל", "אמר", "מותרת", "מסתמא", "בטולי", "מבטיל", "לה", "מימר", "אמר", "איהי", "נפשה", "לא", "אצלה", "לההוא", "גברא", "מצלה", "ליה"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution3.drop 0).take 4 = ["רבי", "יוחנן", "אמר", "אסורה"]) else
  false

theorem readingTheSign (threshold : Prop) (idol : Prop) (avoided : Prop) : (participant «rabbi-yochanan-b-napacha» = true) ∧
    (observation threshold idol avoided → avoided → (¬idol ↔ transfer «rabbi-shimon-b-lakish» threshold idol)) := by
  refine ⟨by decide, ?_⟩
  unfold observation transfer at *
  grind

theorem missingPremise (threshold : Prop) (idol : Prop) (avoided : Prop) : (participant «rabbi-yochanan-b-napacha» = true) ∧
    (observation threshold idol avoided → ¬threshold → (avoided ↔ idol)) := by
  refine ⟨by decide, ?_⟩
  unfold observation at *
  grind

end Talmud.ThresholdReverence
