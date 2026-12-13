import VerifiedTalmud.Catalog

namespace Talmud.MourningCorrection
open Catalog

/- SOURCE: Moed Katan 24a:2–3.
MODELING: Restrict to the two claims distinguished by Rav Pappa. The stronger attribution to Shmuel is for the paired mourning omissions. -/

def reports (p : Person) (intimacy : Prop) (omissions : Prop) (prohibited : Prop) (severe : Prop) := p=«rav-pappa» ∧ (prohibited ↔ intimacy) ∧ (severe ↔ omissions)

theorem separatingTheCases (intimacy : Prop) (omissions : Prop) (prohibited : Prop) (severe : Prop) : reports «rav-pappa» intimacy omissions prohibited severe → ¬(intimacy ∧ omissions) → severe → ¬prohibited := by
  unfold reports at *
  grind

theorem conflatedReading (intimacy : Prop) (omissions : Prop) (prohibited : Prop) (severe : Prop) : reports «rav-pappa» intimacy omissions prohibited severe → (prohibited ∧ severe ↔ intimacy ∧ omissions) := by
  unfold reports at *
  grind

end Talmud.MourningCorrection
