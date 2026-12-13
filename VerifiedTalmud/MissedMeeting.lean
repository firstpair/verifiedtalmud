import VerifiedTalmud.Catalog

namespace Talmud.MissedMeeting
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 6:9:10.
MODELING: Analyze Yohanan and Lakish's interpretation of the overheard words about Samuel. Distinguish desire from a possible subsequent meeting. -/

def reading (p : Person) (dead : Prop) (correct : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (correct → dead)

def meeting (dead : Prop) (met : Prop) := met → ¬dead

theorem consequenceOfConfirmation (dead : Prop) (met : Prop) (correct : Prop) : reading «rabbi-yochanan-b-napacha» dead correct → meeting dead met → correct → ¬met := by
  unfold reading meeting at *
  grind

theorem silenceOfNonmeeting (dead : Prop) (met : Prop) (correct : Prop) : ¬met → ¬correct → meeting dead met ∧ reading «rabbi-yochanan-b-napacha» True correct ∧ reading «rabbi-yochanan-b-napacha» False correct := by
  unfold reading meeting at *
  grind

end Talmud.MissedMeeting
