import VerifiedTalmud.Catalog

namespace Talmud.AttentionOnRepeat
open Catalog

/- SOURCE: Berakhot 33b:30.
MODELING: Rav Pappa proposes recovered concentration as a possible account of repetition. Contrast this with concentration throughout without adopting either as a ruling. -/

def repair (p : Person) (firstFocus : Prop) (secondFocus : Prop) (twice : Prop) := p=«rav-pappa» ∧ twice ∧ ¬firstFocus ∧ secondFocus

def steady (firstFocus : Prop) (secondFocus : Prop) (twice : Prop) := twice ∧ firstFocus ∧ secondFocus

theorem identifyingEvidence (firstFocus : Prop) (secondFocus : Prop) (twice : Prop) : twice → secondFocus → (repair «rav-pappa» firstFocus secondFocus twice ↔ ¬steady firstFocus secondFocus twice) := by
  unfold repair steady at *
  grind

theorem incompleteExplanation (firstFocus : Prop) (secondFocus : Prop) (twice : Prop) : twice → (¬repair «rav-pappa» firstFocus secondFocus twice ∧ ¬steady firstFocus secondFocus twice ↔ ¬secondFocus) := by
  unfold repair steady at *
  grind

end Talmud.AttentionOnRepeat
