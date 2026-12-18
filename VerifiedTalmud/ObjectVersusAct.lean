import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ObjectVersusAct
open Catalog

/- SOURCE: Avodah Zarah 51a:5.
MODELING: Rav differentiates personal liability from the resulting object status in two specified cases. Use first and second for the text’s alternatives and assume one case at a time. -/

def objectVersusAct (p : Person) (first : Prop) (liable : Prop) (prohibited : Prop) := p=rav ∧ (liable ∧ (prohibited ↔ first))

def attribution5 : List String := ["אמר", "ר\"נ", "אמר", "רבה", "בר", "אבוה", "אמר", "רב", "עבודת", "כוכבים", "שעובדין", "אותה", "במקל", "שבר", "מקל", "בפניה", "חייב", "ונאסרת", "זרק", "מקל", "לפניה", "חייב", "ואינה", "נאסרת"]

def participant (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((attribution5.drop 1).take 1 = ["ר\"נ"]) else
  if p = «rabbah-b-avuha» then decide ((attribution5.drop 3).take 3 = ["רבה", "בר", "אבוה"]) else
  false

theorem criterion (first : Prop) (liable : Prop) (prohibited : Prop) (h : objectVersusAct rav first liable prohibited) : (participant «rav-nachman-b-yaakov» = true ∧
     participant «rabbah-b-avuha» = true) ∧
    ((liable ∧ ¬prohibited) ↔ ¬first) := by
  refine ⟨by decide, ?_⟩
  unfold objectVersusAct at *
  grind

theorem consequence (first : Prop) (liable : Prop) (prohibited : Prop) : (participant «rav-nachman-b-yaakov» = true ∧
     participant «rabbah-b-avuha» = true) ∧
    (objectVersusAct rav (¬first) liable (¬prohibited) ↔ objectVersusAct rav first liable prohibited) := by
  refine ⟨by decide, ?_⟩
  unfold objectVersusAct at *
  grind

end Talmud.ObjectVersusAct
