import VerifiedTalmud.Catalog

namespace Talmud.SplitAgencyScope
open Catalog

/- SOURCE: Zevachim 47a:4.
MODELING: Abaye infers a shared principle of thought and action by different agents from the three positions. Treat each position as sufficient for that common principle without inferring adoption of all other rulings. -/

def joint (p : Person) (first : Prop) (second : Prop) (third : Prop) (commonPrinciple : Prop) := p=abaye ∧ (first → commonPrinciple) ∧ (second → commonPrinciple) ∧ (third → commonPrinciple)

theorem commonConsequence (first : Prop) (second : Prop) (third : Prop) (commonPrinciple : Prop) : joint abaye first second third commonPrinciple → ¬commonPrinciple → ¬first ∧ ¬second ∧ ¬third := by
  unfold joint at *
  grind

theorem noMutualEntailment (commonPrinciple : Prop) : commonPrinciple → joint abaye True False False commonPrinciple ∧ joint abaye False True True commonPrinciple := by
  unfold joint at *
  grind

end Talmud.SplitAgencyScope
