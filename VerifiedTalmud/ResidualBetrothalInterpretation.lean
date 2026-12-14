import VerifiedTalmud.Catalog

namespace Talmud.ResidualBetrothalInterpretation
open Catalog

/- SOURCE: Keritot 11a:12.
MODELING: Compare the residual classification of Elazar ben Azarya with the Others. Assume partial and full servitude are mutually exclusive, as are the two partner categories. -/

def elazar (p : Person) (half : Prop) (hebrewPartner : Prop) := p=«rabbi-elazar-b-azaryah» ∧ half ∧ hebrewPartner

def others (full : Prop) (canaanitePartner : Prop) := full ∧ canaanitePartner

theorem separateGrounds (half : Prop) (full : Prop) (hebrewPartner : Prop) (canaanitePartner : Prop) : (¬(half ∧ full) ∨ ¬(hebrewPartner ∧ canaanitePartner)) → ¬(elazar «rabbi-elazar-b-azaryah» half hebrewPartner ∧ others full canaanitePartner) := by
  unfold elazar others at *
  grind

theorem unmatchedPairing (half : Prop) (full : Prop) (hebrewPartner : Prop) (canaanitePartner : Prop) : (half ↔ ¬full) → (hebrewPartner ↔ ¬canaanitePartner) → (¬elazar «rabbi-elazar-b-azaryah» half hebrewPartner ∧ ¬others full canaanitePartner ↔ ¬(half ↔ hebrewPartner)) := by
  unfold elazar others at *
  grind

end Talmud.ResidualBetrothalInterpretation
