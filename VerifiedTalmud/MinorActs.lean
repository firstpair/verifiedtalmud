import VerifiedTalmud.Catalog

namespace Talmud.MinorActs
open Catalog

/- SOURCE: Keritot 3b:22–24.
MODELING: Variables track whether bowing and arm movement count for the Rabbis, and whether the latter is a minor act on Rabbi Akiva's account. Treat the challenge as an implication from counting the lesser movement to counting bowing, then compare the two readings of bowing. -/

def challenge (bow : Prop) (arms : Prop) := arms → bow

def lakish (p : Person) (bow : Prop) (minor : Prop) := p=«rabbi-shimon-b-lakish» ∧ ¬bow ∧ minor

def yohanan (p : Person) (bow : Prop) := p=«rabbi-yochanan-b-napacha» ∧ bow

theorem restrictedClassification (bow : Prop) (arms : Prop) (minor : Prop) : challenge bow arms → lakish «rabbi-shimon-b-lakish» bow minor → minor ∧ ¬arms := by
  unfold challenge lakish at *
  grind

theorem noSymmetricalInference (bow : Prop) (minor : Prop) : yohanan «rabbi-yochanan-b-napacha» bow → challenge bow True ∧ challenge bow False ∧ ¬lakish «rabbi-shimon-b-lakish» bow minor := by
  unfold challenge lakish yohanan at *
  grind

end Talmud.MinorActs
