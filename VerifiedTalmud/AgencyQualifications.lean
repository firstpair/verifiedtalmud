import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.AgencyQualifications
open Catalog

/- SOURCE: Kiddushin 41b:10–11.
MODELING: Test the comparison of Yannai's covenant prerequisite and the subject qualification inferred from Yohanan's bill case. Do not assume the domains coincide. -/

def yan (p : Person) (agent : Prop) (covenant : Prop) := p=«rabbi-yannai» ∧ (agent → covenant)

def john (p : Person) (agent : Prop) (subject : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (agent → subject)

def attribution11 : List String := ["הא", "למה", "לי", "קרא", "מדרבי", "חייא", "בר", "אבא", "א\"ר", "יוחנן", "נפקא", "דא\"ר", "חייא", "בר", "אבא", "א\"ר", "יוחנן", "אין", "העבד", "נעשה", "שליח", "לקבל", "גט", "מיד", "בעלה", "של", "אשה", "לפי.", "שאינו", "בתורת", "גיטין", "וקידושין"]

def participant (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((attribution11.drop 4).take 4 = ["מדרבי", "חייא", "בר", "אבא"]) else
  false

theorem additionalRestriction (agent : Prop) (covenant : Prop) (subject : Prop) : (participant «rabbi-chiyya-b-abba» = true) ∧
    (john «rabbi-yochanan-b-napacha» agent subject ∧ ¬yan «rabbi-yannai» agent covenant ↔ agent ∧ subject ∧ ¬covenant) := by
  refine ⟨by decide, ?_⟩
  unfold yan john at *
  grind

theorem redundancyPremise (covenant : Prop) (subject : Prop) : (participant «rabbi-chiyya-b-abba» = true) ∧
    ((∀ a : Prop, john «rabbi-yochanan-b-napacha» a subject → yan «rabbi-yannai» a covenant) ↔ (subject → covenant)) := by
  refine ⟨by decide, ?_⟩
  unfold john yan
  constructor
  · intro h; have g := h True; grind
  · grind

end Talmud.AgencyQualifications
