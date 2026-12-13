import VerifiedTalmud.Catalog

namespace Talmud.PausesInRefusal
open Catalog

/- SOURCE: Yevamot 106b:6–9.
MODELING: Compare Abaye's continuous prompting for both with Kahana's qualification of Rava's permissive view. Score only the pauses. -/

def strictRule (p : Person) (herPause : Prop) (hisPause : Prop) := p=abaye ∧ ¬herPause ∧ ¬hisPause

def qualified (p : Person) (herPause : Prop) := p=rava ∧ ¬herPause

theorem newlyToleratedPause (herPause : Prop) (hisPause : Prop) : qualified rava herPause ∧ ¬strictRule abaye herPause hisPause ↔ ¬herPause ∧ hisPause := by
  unfold strictRule qualified at *
  grind

theorem whyTheCorrectionMatters (herPause : Prop) : herPause → ¬qualified rava herPause ∧ ¬strictRule abaye herPause False := by
  unfold strictRule qualified at *
  grind

end Talmud.PausesInRefusal
