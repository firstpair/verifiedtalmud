import VerifiedTalmud.Catalog

namespace Talmud.RepudiationTeaching
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 13:7:4.
MODELING: Distinguish the effect of repudiation once made from proactive instruction in the challenge to Haggai’s report. Model the stronger position cumulatively. -/

def report (p : Person) (refused : Prop) (effective : Prop) := p=«rabbi-haggai» ∧ (refused → effective)

def proactive (p : Person) (refused : Prop) (effective : Prop) (taught : Prop) := p=Person.eliezer ∧ taught ∧ (refused → effective)

theorem understatement (refused : Prop) (effective : Prop) (taught : Prop) : refused → (report «rabbi-haggai» refused effective ∧ ¬proactive Person.eliezer refused effective taught ↔ effective ∧ ¬taught) := by
  unfold report proactive at *
  grind

theorem noInstructionInference (refused : Prop) (effective : Prop) : effective → report «rabbi-haggai» refused effective ∧ proactive Person.eliezer refused effective True ∧ ¬proactive Person.eliezer refused effective False := by
  unfold report proactive at *
  grind

end Talmud.RepudiationTeaching
