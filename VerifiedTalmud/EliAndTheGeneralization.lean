import VerifiedTalmud.Catalog

namespace Talmud.EliAndTheGeneralization
open Catalog

/- SOURCE: Chullin 21a:6–7.
MODELING: For the discussion of Eli separate the ordinary sufficient condition from the exceptional explanation invoking age. Do not treat a sufficient condition as necessary or model any causal mechanism. -/

def ordinary (p : Person) (standardCondition : Prop) (conclusion : Prop) := p=«shmuel-(amora)» ∧ (standardCondition → conclusion)

def caseEli (p : Person) (standardCondition : Prop) (exception : Prop) (conclusion : Prop) := p=«eli» ∧ ¬standardCondition ∧ exception ∧ conclusion

theorem compatibility (standardCondition : Prop) (exception : Prop) (conclusion : Prop) : caseEli «eli» standardCondition exception conclusion → ordinary «shmuel-(amora)» standardCondition conclusion ∧ ¬(conclusion → standardCondition) := by
  unfold ordinary caseEli at *
  grind

theorem missingPremise (standardCondition : Prop) (exception : Prop) (conclusion : Prop) : ordinary «shmuel-(amora)» standardCondition conclusion → conclusion → ¬standardCondition → (conclusion → standardCondition ∨ exception) → exception := by
  unfold ordinary at *
  grind

end Talmud.EliAndTheGeneralization
