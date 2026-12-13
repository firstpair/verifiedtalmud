import VerifiedTalmud.Catalog

namespace Talmud.ShemaPauses
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 4:9:3.
MODELING: Compare the two reported locations of Meir’s missing pause with Judah’s separate omission of praise in the first formulation. -/

def first (p : Person) (wordPause : Prop) := p=«rabbi-meir» ∧ ¬wordPause

def second (p : Person) (phrasePause : Prop) := p=«rabbi-meir» ∧ ¬phrasePause

def judah (p : Person) (wordPause : Prop) (praise : Prop) := p=«rabbi-yehudah-b-ilai» ∧ wordPause ∧ ¬praise

theorem locationDifference (wordPause : Prop) (phrasePause : Prop) : ¬(first «rabbi-meir» wordPause ↔ second «rabbi-meir» phrasePause) ↔ ¬(wordPause ↔ phrasePause) := by
  unfold first second at *
  grind

theorem omissionContrast (wordPause : Prop) (phrasePause : Prop) (praise : Prop) : judah «rabbi-yehudah-b-ilai» wordPause praise → ¬first «rabbi-meir» wordPause ∧ (second «rabbi-meir» phrasePause ↔ ¬phrasePause) := by
  unfold first second judah at *
  grind

end Talmud.ShemaPauses
