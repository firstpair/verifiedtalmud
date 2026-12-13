import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kiddushin 4:6:6. The passage distinguishes the ruling attributed to Yose from priestly custom in the case of two convert parents.
MODEL: Compare this custom with the two mixed-parent examples at 4:6:1. No legal or contemporary status determination.
-/
namespace Talmud.CustomDistinction
open Catalog

def passes (rule : Person) (fatherConvert motherConvert : Prop) :=
  rule = «rabbi-yose-b-chalafta» ∨ ¬ (fatherConvert ∧ motherConvert)

def custom (a b : Prop) := ¬ (a ∧ b)

theorem separates (a b : Prop) :
    (passes «rabbi-yose-b-chalafta» a b ∧ ¬ custom a b) ↔ a ∧ b := by
  simp [passes,custom]

theorem sanctionGap (a b : Prop) (sanction : Prop)
    (requires : sanction → ¬ passes «rabbi-yose-b-chalafta» a b) :
    ¬ sanction ∧ (¬ custom a b ↔ a ∧ b) := by
  simp [passes,custom] at *
  exact requires

end Talmud.CustomDistinction
