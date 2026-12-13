import VerifiedTalmud.Catalog

namespace Talmud.JudicialConsequences
open Catalog

/- SOURCE: Sotah 47b:18.
MODELING: Represent the final two links of the homiletic sequence as implications about reported increases, without extending them to individual judgments. -/

def links (gain : Prop) (inverted : Prop) (lament : Prop) := (gain → inverted) ∧ (inverted → lament)

theorem composedWarning (gain : Prop) (inverted : Prop) (lament : Prop) : links gain inverted lament → gain → inverted ∧ lament := by
  unfold links at *
  grind

theorem reverseExclusion (gain : Prop) (inverted : Prop) (lament : Prop) : links gain inverted lament → ¬lament → ¬gain ∧ ¬inverted := by
  unfold links at *
  grind

end Talmud.JudicialConsequences
