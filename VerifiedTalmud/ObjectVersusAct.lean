import VerifiedTalmud.Catalog

namespace Talmud.ObjectVersusAct
open Catalog

/- SOURCE: Avodah Zarah 51a:5.
MODELING: Rav differentiates personal liability from the resulting object status in two specified cases. Use first and second for the text’s alternatives and assume one case at a time. -/

def objectVersusAct (p : Person) (first : Prop) (liable : Prop) (prohibited : Prop) := p=rav ∧ (liable ∧ (prohibited ↔ first))

theorem criterion (first : Prop) (liable : Prop) (prohibited : Prop) (h : objectVersusAct rav first liable prohibited) : (liable ∧ ¬prohibited) ↔ ¬first := by
  unfold objectVersusAct at *
  grind

theorem consequence (first : Prop) (liable : Prop) (prohibited : Prop) : objectVersusAct rav (¬first) liable (¬prohibited) ↔ objectVersusAct rav first liable prohibited := by
  unfold objectVersusAct at *
  grind

end Talmud.ObjectVersusAct
