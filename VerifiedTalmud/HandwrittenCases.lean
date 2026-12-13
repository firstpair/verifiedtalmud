import VerifiedTalmud.Catalog

namespace Talmud.HandwrittenCases
open Catalog

/- SOURCE: Jerusalem Talmud Gittin 9:3:1–5.
MODELING: Test handwriting as a qualification for inclusion in the listed defective instruments. Take the witness exception under Rav to mean the fully witnessed undated case. Qualification does not establish full validity. -/

def included (p : Person) hand (fullWitness : Prop) :=
 (p=«rabbi-yannai» ∧ (hand)) ∨ (p=rav ∧ (hand ∨ fullWitness))

theorem contrast hand (fullWitness : Prop) : included rav hand fullWitness ∧ ¬included «rabbi-yannai» hand fullWitness ↔ fullWitness ∧ ¬hand := by
  have ne : «rabbi-yannai» ≠ rav := by decide
  unfold included; grind

theorem intersection hand (fullWitness : Prop) : ¬included «rabbi-yannai» hand fullWitness ∧ ¬included rav hand fullWitness ↔ ¬hand ∧ ¬fullWitness := by
  have ne : «rabbi-yannai» ≠ rav := by decide
  unfold included; grind

end Talmud.HandwrittenCases
