import VerifiedTalmud.Catalog

namespace Talmud.ScopeOfBathing
open Catalog

/- SOURCE: Moed Katan 15b:5–6.
MODELING: Rav Yosef's citation is tested under broad and restricted attachment of the analogy. Whole means prohibited and partialAllowed refers to the listed exceptions. -/

def broad (p : Person) (analogy : Prop) (whole : Prop) (partialAllowed : Prop) := p=«rav-yosef-b-chiyya» ∧ (analogy → whole ∧ partialAllowed)

def limited (analogy : Prop) (partialAllowed : Prop) := analogy → partialAllowed

theorem sharedConsequence (analogy : Prop) (whole : Prop) (partialAllowed : Prop) : broad «rav-yosef-b-chiyya» analogy whole partialAllowed → analogy → limited analogy partialAllowed ∧ partialAllowed := by
  unfold broad limited at *
  grind

theorem openQuestion (analogy : Prop) (whole : Prop) (partialAllowed : Prop) : limited analogy partialAllowed ∧ ¬broad «rav-yosef-b-chiyya» analogy whole partialAllowed ↔ analogy ∧ partialAllowed ∧ ¬whole := by
  unfold broad limited at *
  grind

end Talmud.ScopeOfBathing
