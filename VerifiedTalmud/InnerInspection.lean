import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.InnerInspection
open Catalog

/- SOURCE: Chullin 43b:2.
MODELING: Rabba's principle recalled by Abaye makes an internal check necessary. The narrative adds an internal positive result. Findings here mean an observation on that internal check. -/

def criterion (p : Person) (inside : Prop) (adequate : Prop) := p=«rabbah-b-nachmani» ∧ (adequate → inside)

def observation (inside : Prop) (findings : Prop) := findings → inside

def attribution2 : List String := ["ההיא", "ספק", "דרוסה", "דאתאי", "לקמיה", "דרבה", "הוה", "קא", "בדיק", "ליה", "רבה", "לוושט", "מאבראי", "אמר", "ליה", "אביי", "והא", "מר", "הוא", "דאמר", "וושט", "אין", "לו", "בדיקה", "אלא", "מבפנים", "אפכיה", "רבה", "ובדקיה", "ואישתכח", "עליה", "תרי", "קורטי", "דמא", "וטרפה", "ורבה", "נמי", "לחדודי", "לאביי", "הוא", "דבעי"]

def participant (p : Person) : Bool :=
  if p = «abaye» then decide ((attribution2.drop 15).take 1 = ["אביי"]) else
  false

theorem exteriorAlone (outside : Prop) (inside : Prop) (adequate : Prop) (findings : Prop) : (participant «abaye» = true) ∧
    (criterion «rabbah-b-nachmani» inside adequate → observation inside findings → outside → ¬inside → ¬adequate ∧ ¬findings) := by
  refine ⟨by decide, ?_⟩
  unfold criterion observation at *
  grind

theorem necessityOnly (inside : Prop) (findings : Prop) : (participant «abaye» = true) ∧
    (observation inside findings → findings → criterion «rabbah-b-nachmani» inside True ∧ criterion «rabbah-b-nachmani» inside False) := by
  refine ⟨by decide, ?_⟩
  unfold criterion observation at *
  grind

end Talmud.InnerInspection
