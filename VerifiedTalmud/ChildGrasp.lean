import VerifiedTalmud.Catalog

namespace Talmud.ChildGrasp
open Catalog

/- SOURCE: Jerusalem Talmud Chagigah 1:1:16.
MODELING: In Yohanan’s report of the Hillel school discussion compare the two exclusive directions of holding. The purity analogy’s favorable classification is narrower than the appearance test. -/

def appearance (p : Person) (childGrips : Prop) (fatherGrips : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (childGrips ∨ fatherGrips)

def favorable (childGrips : Prop) := childGrips

theorem additionalDirection (childGrips : Prop) (fatherGrips : Prop) : appearance «rabbi-yochanan-b-napacha» childGrips fatherGrips ∧ ¬favorable childGrips ↔ fatherGrips ∧ ¬childGrips := by
  unfold appearance favorable at *
  grind

theorem swapInvariant (childGrips : Prop) (fatherGrips : Prop) : appearance «rabbi-yochanan-b-napacha» childGrips fatherGrips ↔ appearance «rabbi-yochanan-b-napacha» fatherGrips childGrips := by
  unfold appearance at *
  grind

end Talmud.ChildGrasp
