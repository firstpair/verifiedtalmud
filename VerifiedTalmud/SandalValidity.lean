import VerifiedTalmud.Catalog

namespace Talmud.SandalValidity
open Catalog

/- SOURCE: Yevamot 103b:19.
MODELING: Rava lists three cases with one prospective restriction and retrospective result. Exclude the unfinished offering clause. No result for unlisted cases is presumed. -/

def ruling (p : Person) (quarantined : Prop) (confirmed : Prop) (cult : Prop) (firstUse : Prop) (valid : Prop) := p=rava ∧ ((quarantined ∨ confirmed ∨ cult) → (¬firstUse ∧ valid))

theorem collapsingTheTwoTests (quarantined : Prop) (confirmed : Prop) (cult : Prop) (firstUse : Prop) (valid : Prop) : ruling rava quarantined confirmed cult firstUse valid → (firstUse ↔ valid) → ¬quarantined ∧ ¬confirmed ∧ ¬cult := by
  unfold ruling at *
  grind

theorem statusUnderdetermined  : ruling rava True False False False True ∧ ruling rava False True False False True := by
  unfold ruling at *
  grind

end Talmud.SandalValidity
