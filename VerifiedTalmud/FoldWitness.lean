import VerifiedTalmud.Catalog

namespace Talmud.FoldWitness
open Catalog

/- SOURCE: Bava Batra 160b:12–14.
MODELING: Hisda reads Huna’s between-fold signatures as external. Yirmeya bar Abba places them outside opposite the text. Test locations only, permitting the two descriptions to overlap. -/

def placement (p : Person) (outside : Prop) (between : Prop) (opposite : Prop) :=
 (p=«rav-huna» ∧ (outside ∧ between)) ∨ (p=«rav-yirmeyah-b-abba» ∧ (outside ∧ opposite))

theorem contrast (outside : Prop) (between : Prop) (opposite : Prop) : (placement «rav-huna» outside between opposite ↔ placement «rav-yirmeyah-b-abba» outside between opposite) ↔ ¬outside ∨ (between ↔ opposite) := by
  have ne : «rav-huna» ≠ «rav-yirmeyah-b-abba» := by decide
  unfold placement; grind

theorem intersection (outside : Prop) (between : Prop) (opposite : Prop) : outside → (placement «rav-huna» outside between opposite ∧ ¬placement «rav-yirmeyah-b-abba» outside between opposite ↔ between ∧ ¬opposite) := by
  have ne : «rav-huna» ≠ «rav-yirmeyah-b-abba» := by decide
  unfold placement; grind

end Talmud.FoldWitness
