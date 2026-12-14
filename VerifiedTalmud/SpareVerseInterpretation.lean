import VerifiedTalmud.Catalog

namespace Talmud.SpareVerseInterpretation
open Catalog

/- SOURCE: Sanhedrin 83b:10–11.
MODELING: Model Simai’s argument as an allocation of one textual teaching between the impure priest and the one awaiting evening. Assume an already settled case gets no duplicate derivation, and no third recipient. -/

def allocation (p : Person) (covered : Prop) (usedFirst : Prop) (usedSecond : Prop) := p=«rebbi-simai» ∧ (usedFirst ∨ usedSecond) ∧ (covered → ¬usedFirst)

theorem transfer (covered : Prop) (usedFirst : Prop) (usedSecond : Prop) : allocation «rebbi-simai» covered usedFirst usedSecond → covered → usedSecond ∧ ¬usedFirst := by
  unfold allocation at *
  grind

theorem dependenceOnExhaustion (covered : Prop) (usedFirst : Prop) (usedSecond : Prop) : allocation «rebbi-simai» covered usedFirst usedSecond → ¬usedSecond → ¬covered ∧ usedFirst := by
  unfold allocation at *
  grind

end Talmud.SpareVerseInterpretation
