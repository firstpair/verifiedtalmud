import VerifiedTalmud.Catalog

namespace Talmud.FestivalAnalogyInterpretation
open Catalog

/- SOURCE: Sukkah 45a:7.
MODELING: Model only the sufficiency direction in Abbahu’s homiletic report. The last two predicates denote scriptural credit by analogy. Leave the abbreviated source of the report unexpanded. -/

def credit (p : Person) (bundled : Prop) (thick : Prop) (altar : Prop) (offering : Prop) := p=«rabbi-abahu» ∧ (bundled ∧ thick → altar ∧ offering)

theorem partialCredit (bundled : Prop) (thick : Prop) (altar : Prop) (offering : Prop) : credit «rabbi-abahu» bundled thick altar offering → ¬(altar ↔ offering) → ¬bundled ∨ ¬thick := by
  unfold credit at *
  grind

theorem underdeterminedConverse  : credit «rabbi-abahu» False True True True ∧ credit «rabbi-abahu» True False True True ∧ ¬credit «rabbi-abahu» True True True False := by
  unfold credit at *
  grind

end Talmud.FestivalAnalogyInterpretation
