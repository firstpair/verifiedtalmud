import VerifiedTalmud.Catalog

namespace Talmud.TellTheScribe
open Catalog

/- SOURCE: Gittin 71b:15–17.
MODELING: Compare the direct wording requirement with a proposal about Yose allowing explicit delegation. The Gemara challenges rather than endorses the concession. -/

def proposed (p : Person) (direct : Prop) (instruct : Prop) := p=«rabbi-yose-b-chalafta» ∧ (direct ∨ instruct)

def literal (direct : Prop) := direct

theorem discriminatingRequest (direct : Prop) (instruct : Prop) : ¬(literal direct ↔ proposed «rabbi-yose-b-chalafta» direct instruct) ↔ instruct ∧ ¬direct := by
  unfold proposed literal at *
  grind

theorem whenSilenceSuffices (direct : Prop) (instruct : Prop) : ¬instruct → (proposed «rabbi-yose-b-chalafta» direct instruct ↔ literal direct) := by
  unfold proposed literal at *
  grind

end Talmud.TellTheScribe
