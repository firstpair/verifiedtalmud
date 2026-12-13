import VerifiedTalmud.Catalog

namespace Talmud.ExactTermPreference
open Catalog

/- SOURCE: Chullin 85a:13–15.
MODELING: Model the reply defending Meir's lexical choice. Limit the comparison to two available bases, permitting equivalent wording only in the absence of the matching expression. -/

def choice (p : Person) (exactTerm : Prop) (synonym : Prop) (chooseExact : Prop) (chooseAlt : Prop) := p=«rabbi-meir» ∧ (chooseExact ↔ exactTerm) ∧ (chooseAlt ↔ synonym ∧ ¬exactTerm)

theorem noCompetingBasis (exactTerm : Prop) (synonym : Prop) (chooseExact : Prop) (chooseAlt : Prop) : choice «rabbi-meir» exactTerm synonym chooseExact chooseAlt → ¬(chooseExact ∧ chooseAlt) ∧ (chooseExact ∨ chooseAlt ↔ exactTerm ∨ synonym) := by
  unfold choice at *
  grind

theorem failedSynonymInference (exactTerm : Prop) (synonym : Prop) (chooseExact : Prop) (chooseAlt : Prop) : choice «rabbi-meir» exactTerm synonym chooseExact chooseAlt → synonym → ¬chooseAlt → exactTerm ∧ chooseExact := by
  unfold choice at *
  grind

end Talmud.ExactTermPreference
