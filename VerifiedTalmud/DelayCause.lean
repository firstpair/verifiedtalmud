import VerifiedTalmud.Catalog

namespace Talmud.DelayCause
open Catalog

/- SOURCE: Ketubot 2b:3–4.
MODELING: Fix a missed wedding deadline. Model Ashi’s proposed reading with voluntary delay by the groom as the positive case. Exclude simultaneous voluntary fault by both parties. -/

def sustenance (p : Person) (groom forcedHim forcedHer : Prop) := p=«rav-ashi» ∧ groom ∧ ¬forcedHim ∧ ¬forcedHer

theorem symm (g a b : Prop) : sustenance «rav-ashi» g a b ↔ sustenance «rav-ashi» g b a := by
  unfold sustenance at *
  grind

theorem gap (g a : Prop) : sustenance «rav-ashi» g a False ∧ ¬sustenance «rav-ashi» g a True ↔ g ∧ ¬a := by
  unfold sustenance at *
  grind

end Talmud.DelayCause
