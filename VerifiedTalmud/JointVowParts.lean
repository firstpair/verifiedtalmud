import VerifiedTalmud.Catalog

namespace Talmud.JointVowParts
open Catalog

/- SOURCE: Jerusalem Talmud Nedarim 10:1:5.
MODELING: Focus on the final teaching where the husband died before annulling. Compare completion by the successor with requiring the original pair. Father denotes prior annulment of his share. -/

def original (father : Prop) (firstHusband : Prop) := father ∧ firstHusband

def completed (father : Prop) (firstHusband : Prop) (lastHusband : Prop) := father ∧ (firstHusband ∨ lastHusband)

theorem successorMatters (father : Prop) (firstHusband : Prop) (lastHusband : Prop) : completed father firstHusband lastHusband ∧ ¬original father firstHusband ↔ father ∧ ¬firstHusband ∧ lastHusband := by
  unfold original completed at *
  grind

theorem noSubstitutionForFather (father : Prop) (firstHusband : Prop) (lastHusband : Prop) : firstHusband ∨ lastHusband → (completed father firstHusband lastHusband ↔ father) := by
  unfold completed at *
  grind

end Talmud.JointVowParts
