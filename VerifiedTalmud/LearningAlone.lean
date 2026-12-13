import VerifiedTalmud.Catalog

namespace Talmud.LearningAlone
open Catalog

/- SOURCE: Ketubot 111a:25.
MODELING: Analyze the letter's response identifying Yohanan as an available teacher. The comparison assumes access and study are distinct, so availability need not establish attendance. -/

def answer (p : Person) (available : Prop) (studies : Prop) (alone : Prop) := p=«rabbi-yochanan-b-napacha» ∧ available ∧ (studies → ¬alone)

def excuse (available : Prop) (alone : Prop) := alone → ¬available

theorem noTeacherExcuse (available : Prop) (studies : Prop) (alone : Prop) : answer «rabbi-yochanan-b-napacha» available studies alone → alone → ¬excuse available alone ∧ ¬studies := by
  unfold answer excuse at *
  grind

theorem learningDoesNotEstablishAttendance (learned : Prop) (available : Prop) : learned → available → answer «rabbi-yochanan-b-napacha» available True False ∧ answer «rabbi-yochanan-b-napacha» available False True := by
  unfold answer at *
  grind

end Talmud.LearningAlone
