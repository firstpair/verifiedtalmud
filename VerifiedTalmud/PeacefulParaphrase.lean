import VerifiedTalmud.Catalog

namespace Talmud.PeacefulParaphrase
open Catalog

/- SOURCE: Bava Metzia 87a:10–11.
MODELING: Sarah speaks of her husband. The report to Abraham uses the first person. Test truth agreement separately from a change of subject without attributing the school teaching to its founder. -/

def original (p : Person) (husbandOld : Prop) := p=«sarah» ∧ husbandOld

def reported (p : Person) (speakerOld : Prop) := p=«abraham» ∧ speakerOld

theorem compatibleAlteration (husbandOld : Prop) (speakerOld : Prop) : original «sarah» husbandOld ∧ reported «abraham» speakerOld ↔ husbandOld ∧ speakerOld := by
  unfold original reported at *
  grind

theorem noEntailmentFromQuotation  : original «sarah» True ∧ ¬reported «abraham» False ∧ ¬original «sarah» False ∧ reported «abraham» True := by
  unfold original reported at *
  grind

end Talmud.PeacefulParaphrase
