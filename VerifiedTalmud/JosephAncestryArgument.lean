import VerifiedTalmud.Catalog

namespace Talmud.JosephAncestryArgument
open Catalog

/- SOURCE: Berakhot 20a:7–8.
MODELING: Represent the protection Yohanan invokes and the separate analogy for Joseph's descendants. Treat it as a premise in the narrative, without asserting a causal mechanism. -/

def claim (p : Person) (lineage : Prop) := p=«rabbi-yochanan-b-napacha» ∧ lineage

def analogy (p : Person) (lineage : Prop) (affected : Prop) := p=«rabbi-yose-b-chanina» ∧ (lineage → ¬affected)

theorem conclusionOfTheReply (lineage : Prop) (affected : Prop) (visibility : Prop) : claim «rabbi-yochanan-b-napacha» lineage → analogy «rabbi-yose-b-chanina» lineage affected → visibility → ¬affected ∧ ¬(visibility → affected) := by
  unfold claim analogy at *
  grind

theorem noDescentInferred (affected : Prop) : ¬affected → analogy «rabbi-yose-b-chanina» False affected ∧ analogy «rabbi-yose-b-chanina» True affected := by
  unfold analogy at *
  grind

end Talmud.JosephAncestryArgument
