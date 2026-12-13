import VerifiedTalmud.Catalog

namespace Talmud.PriesthoodUnassignedOpinions
open Catalog

/- SOURCE: Makkot 11b:13.
MODELING: Track whether the legal analogy is death rather than retrospective nullity. The passage explicitly leaves which speaker held which position open. -/

def ami (p : Person) (amiDeath : Prop) := p=«rabbi-ammi» ∧ amiDeath

def isaac (p : Person) (isaacDeath : Prop) := p=«rabbi-yitzhak-nappaha» ∧ isaacDeath

def split (amiDeath : Prop) (isaacDeath : Prop) := (amiDeath ∨ isaacDeath) ∧ ¬(amiDeath ∧ isaacDeath)

theorem noSharedClassification (amiDeath : Prop) (isaacDeath : Prop) : split amiDeath isaacDeath ↔ (ami «rabbi-ammi» amiDeath ↔ ¬isaac «rabbi-yitzhak-nappaha» isaacDeath) := by
  unfold ami isaac split at *
  grind

theorem neitherAssignmentForced  : split True False ∧ split False True ∧ ami «rabbi-ammi» True ∧ isaac «rabbi-yitzhak-nappaha» True := by
  unfold ami isaac split at *
  grind

end Talmud.PriesthoodUnassignedOpinions
