import VerifiedTalmud.Catalog

namespace Talmud.RelatedJudges
open Catalog

/- SOURCE: Jerusalem Talmud Shevuot 4:1:12–14.
MODELING: Take Zeira's extension beyond parent and child alongside the analogy from witnesses to judges. Parent and other denote disqualifying relationships. The analogy is a one-way exclusion. -/

def reading (p : Person) (parent : Prop) (other : Prop) (witnessRule : Prop) := p=«rav-zera» ∧ (witnessRule ↔ parent ∨ other)

def transfer (witnessRule : Prop) (judgeRule : Prop) := witnessRule → judgeRule

theorem additionalCases (parent : Prop) (other : Prop) (witnessRule : Prop) (judgeRule : Prop) : reading «rav-zera» parent other witnessRule → transfer witnessRule judgeRule → ¬parent → other → judgeRule := by
  unfold reading transfer at *
  grind

theorem converseLimit (parent : Prop) (other : Prop) (witnessRule : Prop) (judgeRule : Prop) : reading «rav-zera» parent other witnessRule → transfer witnessRule judgeRule → judgeRule → (¬witnessRule ↔ ¬parent ∧ ¬other) := by
  unfold reading transfer at *
  grind

end Talmud.RelatedJudges
