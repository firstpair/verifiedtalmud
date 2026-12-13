import VerifiedTalmud.Catalog

namespace Talmud.LanguageBench
open Catalog

/- SOURCE: Sanhedrin 17b:2–3.
MODELING: Reserve one additional person to understand. Speakers can fill that role. Listeners here count only those who cannot speak. Contrast the suggested three-speaker minimum. -/

def minimum (p : Person) (speakers : Nat) (listeners : Nat) := p=rav ∧ 2≤speakers ∧ 3≤speakers+listeners

theorem extraQualification (speakers : Nat) (listeners : Nat) : minimum rav speakers listeners ∧ speakers<3 ↔ speakers=2 ∧ 0<listeners := by
  unfold minimum at *
  grind

theorem listenerSubstitution (speakers : Nat) (listeners : Nat) : minimum rav speakers (listeners+1) → minimum rav (speakers+1) listeners := by
  unfold minimum at *
  grind

end Talmud.LanguageBench
