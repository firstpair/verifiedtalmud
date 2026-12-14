import VerifiedTalmud.Catalog

namespace Talmud.ExpressEvenIfInferred
open Catalog

/- SOURCE: Sanhedrin 41a:7–8.
MODELING: Test the assumption behind the textual redundancy question. Distinguish an independent use in Shimon's reading from the Sages' allowance for explicit restatement. -/

def separate (p : Person) (explicitText : Prop) (inferred : Prop) (otherUse : Prop) := p=«shimon-bar-yochai» ∧ (explicitText ∧ inferred → otherUse)

def redundant (explicitText : Prop) (inferred : Prop) (otherUse : Prop) := explicitText ∧ inferred ∧ ¬otherUse

theorem caseSeparatingTheReadings (explicitText : Prop) (inferred : Prop) (otherUse : Prop) : ¬separate «shimon-bar-yochai» explicitText inferred otherUse ↔ redundant explicitText inferred otherUse := by
  unfold separate redundant at *
  grind

theorem limitOfAnInferenceFromRepetition (explicitText : Prop) (inferred : Prop) (otherUse : Prop) : separate «shimon-bar-yochai» explicitText inferred otherUse → explicitText → ¬otherUse → ¬inferred := by
  unfold separate at *
  grind

end Talmud.ExpressEvenIfInferred
