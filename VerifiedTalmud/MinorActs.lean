import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.MinorActs
open Catalog

/- SOURCE: Keritot 3b:22–24.
MODELING: Variables track whether bowing and arm movement count for the Rabbis, and whether the latter is a minor act on Rabbi Akiva's account. Treat the challenge as an implication from counting the lesser movement to counting bowing, then compare the two readings of bowing. -/

def challenge (bow : Prop) (arms : Prop) := arms → bow

def lakish (p : Person) (bow : Prop) (minor : Prop) := p=«rabbi-shimon-b-lakish» ∧ ¬bow ∧ minor

def yohanan (p : Person) (bow : Prop) := p=«rabbi-yochanan-b-napacha» ∧ bow

def attribution23 : List String := ["ואמר", "ר\"ל", "הא", "מני", "ר\"ע", "היא", "דאמר", "לא", "בעינן", "מעשה", "ור'", "יוחנן", "אמר", "אפי'", "תימא", "רבנן", "כפיפת", "קומתו", "הוי", "מעשה", "מכלל", "דסבירא", "ליה", "לר\"ל", "אליבא", "דרבנן", "כפיפת", "קומתו", "לרבנן", "לא", "הוי", "מעשה", "הקשת", "זרועותיו", "הוי", "מעשה"]

def participant (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((attribution23.drop 4).take 2 = ["ר\"ע", "היא"]) else
  false

theorem restrictedClassification (bow : Prop) (arms : Prop) (minor : Prop) : (participant «rabbi-akiva» = true) ∧
    (challenge bow arms → lakish «rabbi-shimon-b-lakish» bow minor → minor ∧ ¬arms) := by
  refine ⟨by decide, ?_⟩
  unfold challenge lakish at *
  grind

theorem noSymmetricalInference (bow : Prop) (minor : Prop) : (participant «rabbi-akiva» = true) ∧
    (yohanan «rabbi-yochanan-b-napacha» bow → challenge bow True ∧ challenge bow False ∧ ¬lakish «rabbi-shimon-b-lakish» bow minor) := by
  refine ⟨by decide, ?_⟩
  unfold challenge lakish yohanan at *
  grind

end Talmud.MinorActs
