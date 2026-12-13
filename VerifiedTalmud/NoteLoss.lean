import VerifiedTalmud.Catalog

/-!
SOURCE: Shevuot 37b:9. Huna son of Rav Yehoshua responds to Pappa's account of Yohanan's distinction between witnesses and a note.
MODEL: Compare possible failure of evidence with a lien on land.
-/
namespace Talmud.NoteLoss
open Catalog

def liable (v : Person) (canFail lien : Prop) :=
  if v = «rav-pappa» then canFail else ¬ lien

theorem clash (f l : Prop) :
    (liable «rav-pappa» f l ↔ liable «rav-huna-b-r-yehoshua» f l) ↔
    ((f ∨ l) ∧ ¬ (f ∧ l)) := by
  simp [liable, «rav-pappa», «rav-huna-b-r-yehoshua»]
  grind

theorem pair (noteLost : Prop) :
    (liable «rav-pappa» True False ∧ ¬ liable «rav-pappa» noteLost True) ↔ ¬ noteLost := by
  simp [liable]

theorem stable (f g : Prop) :
    liable «rav-huna-b-r-yehoshua» f False ∧ ¬ liable «rav-huna-b-r-yehoshua» g True := by
  simp [liable, «rav-pappa», «rav-huna-b-r-yehoshua»]

end Talmud.NoteLoss
