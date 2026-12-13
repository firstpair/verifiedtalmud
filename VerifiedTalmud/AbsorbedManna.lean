import VerifiedTalmud.Catalog

namespace Talmud.AbsorbedManna
open Catalog

/- SOURCE: Yoma 75b:16.
MODELING: Test Ishmael's answer in a two-source model. Manna leaves no residue. External food supplies the alternative source. A need for the provision is represented by actual residue. -/

def account (p : Person) (external : Prop) (residue : Prop) := p=«rabbi-yishmael-b-elisha» ∧ (residue → external)

def need (residue : Prop) (provision : Prop) := provision → residue

theorem externalSource (external : Prop) (residue : Prop) (provision : Prop) : account «rabbi-yishmael-b-elisha» external residue → need residue provision → provision → external := by
  unfold account need at *
  grind

theorem notABiconditional (external : Prop) : external → account «rabbi-yishmael-b-elisha» external True ∧ need True True ∧ account «rabbi-yishmael-b-elisha» external False ∧ need False False := by
  unfold account need at *
  grind

end Talmud.AbsorbedManna
