import VerifiedTalmud.Catalog

namespace Talmud.MountainObjection
open Catalog

/- SOURCE: Jerusalem Talmud Niddah 3:2:7.
MODELING: Compare the verbal reason attributed to Meir with the Gemara's restriction to the creation narrative. Word means the relevant use of shaping. -/

def verbal (p : Person) (word : Prop) := p=«rabbi-meir» ∧ word

def restricted (word : Prop) (creation : Prop) := word ∧ creation

theorem counterexampleClass (word : Prop) (creation : Prop) : verbal «rabbi-meir» word ∧ ¬restricted word creation ↔ word ∧ ¬creation := by
  unfold verbal restricted at *
  grind

theorem noReverseExtension (word : Prop) : ¬verbal «rabbi-meir» word → ∀ b : Prop, ¬restricted word b := by
  unfold verbal restricted at *
  grind

end Talmud.MountainObjection
