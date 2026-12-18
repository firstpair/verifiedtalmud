import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ResidenceDilemma
open Catalog
set_option autoImplicit false

def test (p : Person) (s a b : Prop) := p=«abaye» ∧ ((a ↔ s) ∧ (b ↔ s))

def attribution1 : List String := ["גמ׳", "יתיב", "אביי", "בר", "אבין", "ורב", "חיננא", "בר", "אבין", "ויתיב", "אביי", "גבייהו", "ויתבי", "וקאמרי", "בשלמא", "ר\"מ", "קסבר", "דירת", "עובד", "כוכבים", "שמה", "דירה", "ולא", "שנא", "חד", "ולא", "שנא", "תרי"]
def attribution2 : List String := ["אלא", "ר'", "אליעזר", "בן", "יעקב", "מאי", "קסבר", "אי", "קסבר", "דירת", "עובד", "כוכבים", "שמה", "דירה", "אפילו", "חד", "נמי", "ניתסר", "ואי", "לא", "שמה", "דירה", "אפי'", "תרי", "נמי", "לא", "ניתסר"]
def attribution3 : List String := ["אמר", "להו", "אביי", "וסבר", "רבי", "מאיר", "דירת", "עכו\"ם", "שמה", "דירה", "והתניא", "חצירו", "של", "עובד", "כוכבים", "הרי", "הוא", "כדיר", "של", "בהמה"]

def participant (p : Person) : Bool :=
  if p = «abaye-b-avin» then decide ((attribution1.drop 2).take 3 = ["אביי", "בר", "אבין"]) else
  if p = «rabbi-hanina-b-avin» then decide ((attribution1.drop 5).take 4 = ["ורב", "חיננא", "בר", "אבין"]) else
  if p = «eliezer-ben-yaakov-courtyard» then decide ((attribution2.drop 1).take 4 = ["ר'", "אליעזר", "בן", "יעקב"]) else
  if p = «rabbi-meir» then decide ((attribution3.drop 4).take 2 = ["רבי", "מאיר"]) else
  false

theorem impossible (s : Prop) : (participant «abaye-b-avin» = true ∧
     participant «rabbi-hanina-b-avin» = true ∧
     participant «rabbi-meir» = true ∧
     participant «eliezer-ben-yaakov-courtyard» = true) ∧
    (¬(test «abaye» s False True) ∧ ¬(test «abaye» s True False)) := by
  refine ⟨by decide, ?_⟩
  unfold test at *
  grind

theorem meir (s : Prop) (x : test «abaye» s True True) : (participant «abaye-b-avin» = true ∧
     participant «rabbi-hanina-b-avin» = true ∧
     participant «rabbi-meir» = true ∧
     participant «eliezer-ben-yaakov-courtyard» = true) ∧
    (s ∧ ¬(test «abaye» False True True)) := by
  refine ⟨by decide, ?_⟩
  unfold test at *
  grind

end Talmud.ResidenceDilemma
