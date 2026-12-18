import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.UnevenHouses
open Catalog

/- SOURCE: Eruvin 85b:7–8.
MODELING: Model Rava's answer to the attempted inference from Rav's ruling through a separate concern attached to differing heights. Limit the test to these two grounds. -/

def reason (p : Person) (unequal : Prop) (airBlock : Prop) (barred : Prop) := p=rava ∧ (barred ↔ unequal ∨ airBlock)

def failedInference (p : Person) (airBlock : Prop) (barred : Prop) := p=rav ∧ barred ∧ ¬airBlock

def attribution7 : List String := ["אמר", "ליה", "רבינא", "לרבא", "מי", "אמר", "רב", "הכי", "והא", "איתמר", "שני", "בתים", "משני", "צידי", "רשות", "הרבים", "רבה", "בר", "רב", "הונא", "אמר", "רב", "אסור", "לזרוק", "מזה", "לזה", "ושמואל", "אמר", "מותר", "לזרוק", "מזה", "לזה"]

def participant (p : Person) : Bool :=
  if p = «ravina-unspecified» then decide ((attribution7.drop 2).take 1 = ["רבינא"]) else
  if p = «rabbah-b-rav-huna» then decide ((attribution7.drop 16).take 4 = ["רבה", "בר", "רב", "הונא"]) else
  if p = «shmuel-(amora)» then decide ((attribution7.drop 26).take 1 = ["ושמואל"]) else
  false

theorem alternativeGround (unequal : Prop) (airBlock : Prop) (barred : Prop) : (participant «ravina-unspecified» = true ∧
     participant «rabbah-b-rav-huna» = true ∧
     participant «shmuel-(amora)» = true) ∧
    (reason rava unequal airBlock barred → (failedInference rav airBlock barred ↔ unequal ∧ ¬airBlock)) := by
  refine ⟨by decide, ?_⟩
  unfold reason failedInference at *
  grind

theorem separatingConfiguration (unequal : Prop) (airBlock : Prop) (barred : Prop) : (participant «ravina-unspecified» = true ∧
     participant «rabbah-b-rav-huna» = true ∧
     participant «shmuel-(amora)» = true) ∧
    (reason rava unequal airBlock barred → ¬unequal → (barred ↔ airBlock)) := by
  refine ⟨by decide, ?_⟩
  unfold reason at *
  grind

end Talmud.UnevenHouses
