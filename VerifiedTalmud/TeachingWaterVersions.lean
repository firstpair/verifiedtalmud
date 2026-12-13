import VerifiedTalmud.Catalog

namespace Talmud.TeachingWaterVersions
open Catalog

/- SOURCE: Berakhot 22b:6–8.
MODELING: In the sick person's case compare the two reports on whether teaching always requires the larger measure. Large means forty seah available, otherwise only the smaller treatment. Do not assign anonymous positions within the pairs. -/

def strict (teaching : Prop) (large : Prop) := ¬teaching ∨ large

def exceptional (teaching : Prop) (involuntary : Prop) (large : Prop) := ¬teaching ∨ large ∨ involuntary

theorem exceptionalTeachingCase (teaching : Prop) (involuntary : Prop) (large : Prop) : ¬(strict teaching large ↔ exceptional teaching involuntary large) ↔ teaching ∧ involuntary ∧ ¬large := by
  unfold strict exceptional at *
  grind

theorem commonFailure (teaching : Prop) (involuntary : Prop) (large : Prop) : ¬strict teaching large ∧ ¬exceptional teaching involuntary large ↔ teaching ∧ ¬large ∧ ¬involuntary := by
  unfold strict exceptional at *
  grind

end Talmud.TeachingWaterVersions
