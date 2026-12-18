import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.DocumentInAbsence
open Catalog

/- SOURCE: Bava Kamma 112b:8.
MODELING: Compare Rav's allowance to Rabbi Yohanan's presence requirement for authenticating the instrument. Assume otherwise sufficient evidence and no procedural obstacles beyond those shown. -/

def ravView (p : Person) (evidence : Prop) (validated : Prop) := p=rav ∧ (validated ↔ evidence)

def other (p : Person) (evidence : Prop) (presentParty : Prop) (validated : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (validated ↔ evidence ∧ presentParty)

def attribution8 : List String := ["אמר", "רב", "מקיימין", "את", "השטר", "שלא", "בפני", "בעל", "דין", "ור'", "יוחנן", "אמר", "אין", "מקיימין", "את", "השטר", "שלא", "בפני", "בעל", "דין", "א\"ל", "רב", "ששת", "לרבי", "יוסי", "בר", "אבהו", "אסברה", "לך", "טעמיה", "דרבי", "יוחנן", "אמר", "קרא", "(שמות", "כא,", "כט)", "והועד", "בבעליו", "ולא", "ישמרנו", "אמרה", "תורה", "יבא", "בעל", "השור", "ויעמוד", "על", "שורו"]

def participant (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((attribution8.drop 21).take 2 = ["רב", "ששת"]) else
  if p = «rabbi-yosei-bar-abbahu» then decide ((attribution8.drop 23).take 4 = ["לרבי", "יוסי", "בר", "אבהו"]) else
  false

theorem decisiveSetting (evidence : Prop) (presentParty : Prop) (validated : Prop) : (participant «rav-sheshet» = true ∧
     participant «rabbi-yosei-bar-abbahu» = true) ∧
    (¬(ravView rav evidence validated ↔ other «rabbi-yochanan-b-napacha» evidence presentParty validated) ↔ evidence ∧ ¬presentParty) := by
  refine ⟨by decide, ?_⟩
  unfold ravView other at *
  grind

theorem reasonForRejection (evidence : Prop) (presentParty : Prop) (validated : Prop) : (participant «rav-sheshet» = true ∧
     participant «rabbi-yosei-bar-abbahu» = true) ∧
    (¬validated → (ravView rav evidence validated ∧ other «rabbi-yochanan-b-napacha» evidence presentParty validated ↔ ¬evidence)) := by
  refine ⟨by decide, ?_⟩
  unfold ravView other at *
  grind

end Talmud.DocumentInAbsence
