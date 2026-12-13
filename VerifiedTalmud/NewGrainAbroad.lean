import VerifiedTalmud.Catalog

namespace Talmud.NewGrainAbroad
open Catalog

/- SOURCE: Jerusalem Talmud Kiddushin 1:8:1.
MODELING: Outside the Land, listed means orlah or mixed species. Compare the baseline exceptions with Eliezer’s addition. -/

def baseRule (dependent : Prop) (listed : Prop) := ¬dependent ∨ listed

def extended (p : Person) (dependent : Prop) (listed : Prop) (newCrop : Prop) := p=Person.eliezer ∧ (¬dependent ∨ listed ∨ newCrop)

theorem additionalClass (dependent : Prop) (listed : Prop) (newCrop : Prop) : extended Person.eliezer dependent listed newCrop ∧ ¬baseRule dependent listed ↔ dependent ∧ ¬listed ∧ newCrop := by
  unfold baseRule extended at *
  grind

theorem exclusionTest (dependent : Prop) (listed : Prop) (newCrop : Prop) : ¬extended Person.eliezer dependent listed newCrop ↔ dependent ∧ ¬listed ∧ ¬newCrop := by
  unfold extended at *
  grind

end Talmud.NewGrainAbroad
