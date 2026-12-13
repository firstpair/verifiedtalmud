import VerifiedTalmud.Catalog

namespace Talmud.EscapeAndRedemption
open Catalog

/- SOURCE: Gittin 38a:5–9.
MODELING: Compare the timing distinction in Abaye's account with Rava's distinction between escape and redemption. Test sufficient conditions stated here only. In both readings the escaped person after despair is free. -/

def abayeView (p : Person) (despair : Prop) (escape : Prop) (freed : Prop) := p=abaye ∧ (¬despair ∧ ¬escape → ¬freed) ∧ (despair ∧ escape → freed)

def ravaView (p : Person) (despair : Prop) (escape : Prop) (freed : Prop) := p=rava ∧ (despair → (freed ↔ escape))

theorem commonConclusion (despair : Prop) (escape : Prop) (freed : Prop) : despair → escape → ((abayeView abaye despair escape freed ↔ freed) ∧ (ravaView rava despair escape freed ↔ freed)) := by
  unfold abayeView ravaView at *
  grind

theorem scopeOfTheAnswer (despair : Prop) (escape : Prop) (freed : Prop) : despair → (abayeView abaye despair escape freed ∧ ¬ravaView rava despair escape freed ↔ ¬escape ∧ freed) := by
  unfold abayeView ravaView at *
  grind

end Talmud.EscapeAndRedemption
