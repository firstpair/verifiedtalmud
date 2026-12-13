import VerifiedTalmud.Catalog

namespace Talmud.MourningReciprocity
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 7:5:2.
MODELING: Interpret Akiva’s three reciprocity appeals as separate conditional expectations, without treating reciprocity as a guaranteed social outcome. -/

def mourningReciprocity (p : Person) (eulogize : Prop) (bury : Prop) (escort : Prop) (receiveE : Prop) (receiveB : Prop) (receiveA : Prop) := p=Person.akiva ∧ ((eulogize → receiveE) ∧ (bury → receiveB) ∧ (escort → receiveA))

theorem criterion (eulogize : Prop) (bury : Prop) (escort : Prop) (receiveE : Prop) (receiveB : Prop) (receiveA : Prop) (h : eulogize ∧ bury ∧ escort) : ¬mourningReciprocity Person.akiva eulogize bury escort receiveE receiveB receiveA ↔ ¬receiveE ∨ ¬receiveB ∨ ¬receiveA := by
  unfold mourningReciprocity at *
  grind

theorem consequence (eulogize : Prop) (bury : Prop) (escort : Prop) : mourningReciprocity Person.akiva eulogize bury escort False False False ↔ ¬eulogize ∧ ¬bury ∧ ¬escort := by
  unfold mourningReciprocity at *
  grind

end Talmud.MourningReciprocity
