import VerifiedTalmud.Catalog

namespace Talmud.CoupledReleases
open Catalog

/- SOURCE: Moed Katan 2b:17–19.
MODELING: Use Rabbi's two Torah-level implications. Test Rava's separate limitation to primary labors without deriving a verdict for the rabbinic layer. -/

def coupling (p : Person) (land : Prop) (money : Prop) := p=rabi ∧ (land → money) ∧ (¬land → ¬money)

def scopeRule (p : Person) (land : Prop) (primary : Prop) := p=rava ∧ land ∧ primary

theorem reverseInference (land : Prop) (money : Prop) : coupling rabi land money → (money ↔ land) := by
  unfold coupling at *
  grind

theorem differentReasonsForExclusion (land : Prop) (money : Prop) (primary : Prop) : coupling rabi land money → money → (¬scopeRule rava land primary ↔ ¬primary) := by
  unfold coupling scopeRule at *
  grind

end Talmud.CoupledReleases
