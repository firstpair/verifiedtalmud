import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.PersonalFine
open Catalog
set_option autoImplicit false

def claim (p : Person) (o w : Prop) := p=«rabbi-akiva» ∧ (¬(o ∧ w))

def attribution4 : List String := ["מתני׳", "יתומה", "שנתארסה", "ונתגרשה", "ר'", "אלעזר", "אומר", "האונס", "חייב", "והמפתה", "פטור:"]
def attribution5 : List String := ["גמ׳", "אמר", "רבה", "בר", "בר", "חנה", "אמר", "ר'", "יוחנן", "ר\"א", "בשיטת", "ר\"ע", "רבו", "אמרה", "דאמר", "יש", "לה", "קנס", "וקנסה", "לעצמה", "ממאי", "מדקתני", "יתומה", "ר\"א", "אומר", "האונס", "חייב", "והמפתה", "פטור"]

def participant (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shamua» then decide ((attribution4.drop 4).take 2 = ["ר'", "אלעזר"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((attribution5.drop 2).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution5.drop 7).take 2 = ["ר'", "יוחנן"]) else
  false

theorem waiver (o w : Prop) (h : ¬claim «rabbi-akiva» o w) : (participant «rabbi-elazar-b-shamua» = true ∧
     participant «rabbah-bar-bar-chanah» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    (o ∧ w ∧ claim «rabbi-akiva» o False) := by
  refine ⟨by decide, ?_⟩
  unfold claim at *
  grind

theorem difference (o : Prop) : (participant «rabbi-elazar-b-shamua» = true ∧
     participant «rabbah-bar-bar-chanah» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    ((claim «rabbi-akiva» o False ∧ ¬claim «rabbi-akiva» o True) ↔ o) := by
  refine ⟨by decide, ?_⟩
  unfold claim at *
  grind

end Talmud.PersonalFine
