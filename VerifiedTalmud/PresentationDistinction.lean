import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.PresentationDistinction
open Catalog

/- SOURCE: Chullin 90b:4–8.
MODELING: For the disputed portion of the burnt offering, distinguish bringing up from offering. The Gemara reconciles intact presentation with Rav Huna's restriction to permitted material. Allowed refers to consumption. No converse for allowed material is presumed. -/

def restriction (p : Person) (allowed : Prop) (offered : Prop) := p=«rav-huna» ∧ (offered → allowed)

def presentation (raised : Prop) := raised

def strongReading (raised : Prop) (offered : Prop) := raised → offered

def attribution4 : List String := ["אמר", "רב", "הונא", "גיד", "הנשה", "של", "עולה", "חולצו", "לתפוח", "אמר", "רב", "חסדא", "מרי", "דיכי", "מי", "כתיב", "על", "כן", "לא", "יאכל", "המזבח", "(בראשית", "לב,", "לג)", "על", "כן", "לא", "יאכלו", "בני", "ישראל", "כתיב"]
def attribution7 : List String := ["לא", "מעלהו", "וחולצו", "ומאחר", "שחולצו", "למה", "מעלהו", "משום", "שנאמר", "(מלאכי", "א,", "ח)", "הקריבהו", "נא", "לפחתך"]

def participant (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((attribution4.drop 10).take 2 = ["רב", "חסדא"]) else
  if p = «malachi» then decide ((attribution7.drop 9).take 1 = ["(מלאכי"]) else
  false

theorem readingTheBaraita (allowed : Prop) (raised : Prop) (offered : Prop) : (participant «rav-chisda» = true ∧
     participant «malachi» = true) ∧
    (¬allowed → presentation raised → (restriction «rav-huna» allowed offered ↔ ¬strongReading raised offered)) := by
  refine ⟨by decide, ?_⟩
  unfold restriction presentation strongReading at *
  grind

theorem limitOfExclusion (allowed : Prop) (raised : Prop) (offered : Prop) : (participant «rav-chisda» = true ∧
     participant «malachi» = true) ∧
    (¬allowed → (restriction «rav-huna» allowed offered ∧ strongReading raised offered → ¬raised) ∧ (restriction «rav-huna» allowed False ∧ presentation True)) := by
  refine ⟨by decide, ?_⟩
  unfold restriction presentation strongReading at *
  grind

end Talmud.PresentationDistinction
