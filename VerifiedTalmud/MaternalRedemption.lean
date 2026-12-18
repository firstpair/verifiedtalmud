import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.MaternalRedemption
open Catalog

/- SOURCE: Bekhorot 47a:12–15.
MODELING: Compare the grounds offered by Rav Pappa and the report in Rava's name for the firstborn exemption. Use distinct paternal cases. A lineage flaw on one view does not eliminate the maternal status in Rav Pappa's case. The implications give sufficient cases only. -/

def pappa (p : Person) (gentileFather : Prop) (leviteMother : Prop) (exempt : Prop) := p=«rav-pappa» ∧ (gentileFather ∧ leviteMother → exempt)

def womb (p : Person) (israeliteFather : Prop) (leviteMother : Prop) (exempt : Prop) := p=rava ∧ (israeliteFather ∧ leviteMother → exempt)

def limited (gentileFather : Prop) (leviteMother : Prop) (flawed : Prop) (exempt : Prop) := gentileFather ∧ leviteMother ∧ ¬flawed → exempt

def attribution12 : List String := ["אמר", "רב", "אדא", "בר", "אהבה", "לוייה", "שילדה", "בנה", "פטור", "מה'", "סלעים", "דאיעבר", "ממאן", "אילימא", "דאיעבר", "מכהן", "ומלוי", "מאי", "איריא", "לוייה", "אפילו", "ישראלית", "נמי"]
def attribution15 : List String := ["מר", "בריה", "דרב", "יוסף", "אמר", "משמיה", "דרבא", "לעולם", "דאיעבר", "מישראל", "ושאני", "התם", "דאמר", "קרא", "פטר", "רחם", "בפטר", "רחם", "תלא", "רחמנא"]

def participant (p : Person) : Bool :=
  if p = «rav-adda-bar-ahava-unspecified» then decide ((attribution12.drop 1).take 4 = ["רב", "אדא", "בר", "אהבה"]) else
  if p = «mar-b-rav-yosef» then decide ((attribution15.drop 0).take 4 = ["מר", "בריה", "דרב", "יוסף"]) else
  false

theorem effectOfAFlaw (gentileFather : Prop) (leviteMother : Prop) (flawed : Prop) (exempt : Prop) : (participant «rav-adda-bar-ahava-unspecified» = true ∧
     participant «mar-b-rav-yosef» = true) ∧
    (limited gentileFather leviteMother flawed exempt ∧ ¬pappa «rav-pappa» gentileFather leviteMother exempt ↔ gentileFather ∧ leviteMother ∧ flawed ∧ ¬exempt) := by
  refine ⟨by decide, ?_⟩
  unfold pappa limited at *
  grind

theorem additionalExplanation (gentileFather : Prop) (israeliteFather : Prop) (leviteMother : Prop) (exempt : Prop) : (participant «rav-adda-bar-ahava-unspecified» = true ∧
     participant «mar-b-rav-yosef» = true) ∧
    (¬(gentileFather ∧ israeliteFather) → (pappa «rav-pappa» gentileFather leviteMother exempt ∧ ¬womb rava israeliteFather leviteMother exempt ↔ israeliteFather ∧ leviteMother ∧ ¬exempt)) := by
  refine ⟨by decide, ?_⟩
  unfold pappa womb at *
  grind

end Talmud.MaternalRedemption
