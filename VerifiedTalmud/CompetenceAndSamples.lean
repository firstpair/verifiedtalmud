import VerifiedTalmud.Catalog

namespace Talmud.CompetenceAndSamples
open Catalog

/- SOURCE: Chullin 9a:3–4.
MODELING: Compare Shmuel's knowledge requirement with reliance on two or three observed successes. Ignore all other conditions. Observations do not assert anything about unobserved performance. -/

def knowledge (p : Person) (trained : Prop) := p=«shmuel-(amora)» ∧ trained

def sample (trials : Nat) (passed : Nat) := (trials=2 ∨ trials=3) ∧ passed=trials

theorem disputedConfidence (trials : Nat) (passed : Nat) (trained : Prop) : sample trials passed → (¬knowledge «shmuel-(amora)» trained ↔ ¬trained) := by
  unfold knowledge sample at *
  grind

theorem thirdSuccess (trials : Nat) (passed : Nat) (trained : Prop) : trials=2 → (sample trials passed ∧ ¬knowledge «shmuel-(amora)» trained ↔ sample (trials+1) (passed+1) ∧ ¬trained) := by
  unfold knowledge sample at *
  grind

end Talmud.CompetenceAndSamples
