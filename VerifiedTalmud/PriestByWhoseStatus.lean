import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.PriestByWhoseStatus
open Catalog

/- SOURCE: Bekhorot 47a:22–23.
MODELING: Compare Rava's reported Israelite-father construction with the answer for Pappa. On the latter reading the woman's designation is explained through her son's status. Restrict to the priestly example. -/

def earlier (p : Person) (fatherPriest : Prop) (motherPriest : Prop) := p=rava ∧ ¬fatherPriest ∧ motherPriest

def later (p : Person) (fatherPriest : Prop) (motherPriest : Prop) (sonPriest : Prop) := p=«rav-pappa» ∧ fatherPriest ∧ ¬motherPriest ∧ sonPriest

def attribution22 : List String := ["הניחא", "למר", "בריה", "דרב", "יוסף", "משמיה", "דרבא", "דאמר", "דאיעבר", "מישראל", "מוקי", "לה", "בדאיעבר", "מישראל", "אלא", "לרב", "פפא", "במאי", "מוקי", "לה"]

def participant (p : Person) : Bool :=
  if p = «mar-b-rav-yosef» then decide ((attribution22.drop 1).take 4 = ["למר", "בריה", "דרב", "יוסף"]) else
  false

theorem parentalRoles (fatherPriest : Prop) (motherPriest : Prop) (sonPriest : Prop) : (participant «mar-b-rav-yosef» = true) ∧
    (earlier rava fatherPriest motherPriest ∨ later «rav-pappa» fatherPriest motherPriest sonPriest → (fatherPriest ↔ ¬motherPriest) ∧ (fatherPriest ↔ later «rav-pappa» fatherPriest motherPriest sonPriest)) := by
  refine ⟨by decide, ?_⟩
  unfold earlier later at *
  grind

theorem mothersStatusIsNotForced (fatherPriest : Prop) (motherPriest : Prop) (sonPriest : Prop) : (participant «mar-b-rav-yosef» = true) ∧
    ((later «rav-pappa» fatherPriest motherPriest sonPriest → ¬(sonPriest → motherPriest)) ∧ (earlier rava fatherPriest motherPriest ∨ later «rav-pappa» fatherPriest motherPriest sonPriest → ¬sonPriest → earlier rava fatherPriest motherPriest)) := by
  refine ⟨by decide, ?_⟩
  unfold earlier later at *
  grind

end Talmud.PriestByWhoseStatus
