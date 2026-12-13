import VerifiedTalmud.Catalog

namespace Talmud.CorrectedProverb
open Catalog

/- SOURCE: Megillah 16b:5–6.
MODELING: Read the proverb as presupposing present eminence despite lower relative standing. Compare the rejected brothers context with the revised father context in the transmission of Benjamin bar Yefet. -/

def firstReading (p : Person) (hour : Prop) (belowBrothers : Prop) := p=«rebbi-benjamin-bar-jephet» ∧ hour ∧ belowBrothers

def revised (p : Person) (hour : Prop) (belowFather : Prop) := p=«rebbi-benjamin-bar-jephet» ∧ hour ∧ belowFather

theorem changeOfComparator (hour : Prop) (belowBrothers : Prop) (belowFather : Prop) : revised «rebbi-benjamin-bar-jephet» hour belowFather ∧ ¬firstReading «rebbi-benjamin-bar-jephet» hour belowBrothers ↔ hour ∧ belowFather ∧ ¬belowBrothers := by
  unfold firstReading revised at *
  grind

theorem whyCorrectionMatters (hour : Prop) (belowBrothers : Prop) (belowFather : Prop) : ¬belowBrothers → (¬firstReading «rebbi-benjamin-bar-jephet» hour belowBrothers ∧ ¬revised «rebbi-benjamin-bar-jephet» hour belowFather ↔ ¬hour ∨ ¬belowFather) := by
  unfold firstReading revised at *
  grind

end Talmud.CorrectedProverb
