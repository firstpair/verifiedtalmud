import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.RelatedJudges
open Catalog

/- SOURCE: Jerusalem Talmud Shevuot 4:1:12–14.
MODELING: Take Zeira's extension beyond parent and child alongside the analogy from witnesses to judges. Parent and other denote disqualifying relationships. The analogy is a one-way exclusion. -/

def reading (p : Person) (parent : Prop) (other : Prop) (witnessRule : Prop) := p=«rav-zera» ∧ (witnessRule ↔ parent ∨ other)

def transfer (witnessRule : Prop) (judgeRule : Prop) := witnessRule → judgeRule

def attribution14 : List String := ["עַד", "כְּדוֹן", "כְרִבִּי", "עֲקִיבָה."]

def participant (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((attribution14.drop 2).take 2 = ["כְרִבִּי", "עֲקִיבָה."]) else
  false

theorem additionalCases (parent : Prop) (other : Prop) (witnessRule : Prop) (judgeRule : Prop) : (participant «rabbi-akiva» = true) ∧
    (reading «rav-zera» parent other witnessRule → transfer witnessRule judgeRule → ¬parent → other → judgeRule) := by
  refine ⟨by decide, ?_⟩
  unfold reading transfer at *
  grind

theorem converseLimit (parent : Prop) (other : Prop) (witnessRule : Prop) (judgeRule : Prop) : (participant «rabbi-akiva» = true) ∧
    (reading «rav-zera» parent other witnessRule → transfer witnessRule judgeRule → judgeRule → (¬witnessRule ↔ ¬parent ∧ ¬other)) := by
  refine ⟨by decide, ?_⟩
  unfold reading transfer at *
  grind

end Talmud.RelatedJudges
