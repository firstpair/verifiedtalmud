import VerifiedTalmud.Catalog

namespace Talmud.TwoAgentChallenge
open Catalog

/- SOURCE: Chullin 29b:12–14.
MODELING: Compare Rava's proposed distinguishing example with Rav Yosef's objection to validity of its two-agent premise. Track legal attribution alone. -/

def proposal (p : Person) (valid : Prop) (two : Prop) (firstAffected : Prop) (lastAffected : Prop) := p=rava ∧ valid ∧ two ∧ ¬firstAffected ∧ lastAffected

def restriction (p : Person) (valid : Prop) (two : Prop) := p=«rav-yosef-b-chiyya» ∧ (two → ¬valid)

theorem blockedExample (valid : Prop) (two : Prop) (firstAffected : Prop) (lastAffected : Prop) : restriction «rav-yosef-b-chiyya» valid two → ¬proposal rava valid two firstAffected lastAffected := by
  unfold proposal restriction at *
  grind

theorem noTestByOutcomesAlone (valid : Prop) (two : Prop) (firstAffected : Prop) (lastAffected : Prop) : two → ¬firstAffected → lastAffected → (restriction «rav-yosef-b-chiyya» valid two ↔ ¬valid) := by
  unfold restriction at *
  grind

end Talmud.TwoAgentChallenge
