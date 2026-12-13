import VerifiedTalmud.Catalog

namespace Talmud.RecognitionObjection
open Catalog

/- SOURCE: Taanit 5b:10.
MODELING: Analyze only the scope of the rhetorical challenge by Rav Nahman and the qualified reply. No physiological claim is endorsed. -/

def objection (p : Person) (saidName : Prop) (effect : Prop) := p=«rav-nachman-b-yaakov» ∧ saidName ∧ ¬effect

def reply (saidName : Prop) (knew : Prop) (recognized : Prop) (effect : Prop) := saidName ∧ knew ∧ recognized → effect

theorem qualificationNeeded (saidName : Prop) (knew : Prop) (recognized : Prop) (effect : Prop) : objection «rav-nachman-b-yaakov» saidName effect → (reply saidName knew recognized effect ↔ ¬knew ∨ ¬recognized) := by
  unfold objection reply at *
  grind

theorem decisiveChallenge (saidName : Prop) (knew : Prop) (recognized : Prop) (effect : Prop) : objection «rav-nachman-b-yaakov» saidName effect → knew → recognized → ¬reply saidName knew recognized effect := by
  unfold objection reply at *
  grind

end Talmud.RecognitionObjection
