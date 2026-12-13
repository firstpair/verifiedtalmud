import VerifiedTalmud.Catalog

namespace Talmud.PrisonInferences
open Catalog

/- SOURCE: Eruvin 21b:15.
MODELING: Represent the two separate a fortiori comparisons on scrupulousness as implications. The antecedents hold in the narrative, but we vary them to distinguish the two arguments. -/

def comparisons (old : Prop) (young : Prop) (confined : Prop) (free : Prop) := (old → young) ∧ (confined → free)

theorem jointConclusion (old : Prop) (young : Prop) (confined : Prop) (free : Prop) : comparisons old young confined free → old ∧ confined → young ∧ free := by
  unfold comparisons at *
  grind

theorem separatePremises  : comparisons False False True True ∧ comparisons False True True True ∧ ¬comparisons True False True True := by
  unfold comparisons at *
  grind

end Talmud.PrisonInferences
